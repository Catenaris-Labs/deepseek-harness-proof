namespace Model.Sha256

-- SHA-256 initial state and round constants, FIPS 180-4 sections 4.2.2 and 5.3.3.
private def initial : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
  0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]

private def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def rotr (x n : UInt32) := (x >>> n) ||| (x <<< (32-n))

private def compress (hash : Array UInt32) (bytes : Array UInt8) (offset : Nat) : Array UInt32 := Id.run do
  let mut words := Array.emptyWithCapacity 64
  for i in [:16] do
    let mut w : UInt32 := 0
    for j in [:4] do w := (w <<< 8) ||| bytes[offset + 4*i + j]!.toUInt32
    words := words.push w
  for i in [16:64] do
    let x := words[i-15]!
    let y := words[i-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    words := words.push (words[i-16]! + s0 + words[i-7]! + s1)
  let mut work := hash
  for i in [:64] do
    let a := work[0]!
    let b := work[1]!
    let c := work[2]!
    let e := work[4]!
    let f := work[5]!
    let g := work[6]!
    let choose := (e &&& f) ^^^ ((~~~e) &&& g)
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t1 := work[7]! + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + choose + constants[i]! + words[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + majority
    work := #[t1+t2,a,b,c,work[3]!+t1,e,f,g]
  return hash.zipWith (· + ·) work

def hex (input : List UInt8) : String := Id.run do
  let n := input.length
  let zeros := (119 - n % 64) % 64
  let lengthBytes := (List.range 8).map fun i => ((n * 8) >>> (8*(7-i))).toUInt8
  let padded := (input ++ [0x80] ++ List.replicate zeros 0 ++ lengthBytes).toArray
  let mut hash := initial
  for i in [:padded.size / 64] do hash := compress hash padded (64*i)
  return String.join (hash.toList.map fun word => word.toBitVec.toHex)

#guard hex [] == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex "abc".toUTF8.data.toList == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

end Model.Sha256
