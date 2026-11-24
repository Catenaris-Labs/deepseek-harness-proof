import Unit25
namespace FileVersionCertificate
inductive Payload | empty | alpha | beta | abc
inductive Url | missing | stale | version (p : Payload)
def bytes : Payload → List UInt8
  | .empty => [] | .alpha => [206,177] | .beta => [206,178] | .abc => [97,98,99]
-- The route proof is parametric in the hash implementation. Pin the four
-- concrete wire tokens independently and cross-check them with the SHA model.
def token : Payload → String
  | .empty => "sha256-e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  | .alpha => "sha256-3e32da9648c78feedcc821d56e483c126dcd270e9fe49973c528e3a88912d557"
  | .beta => "sha256-2245c1c8daf7694bc2b2fe9f156c39f4bac6c788dc32e42bccb74554af2b5d86"
  | .abc => "sha256-ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

#guard [Payload.empty,.alpha,.beta,.abc].all (fun p => token p == "sha256-" ++ Model.Sha256.hex (bytes p))
def requested : Url → Option String
  | .missing => none | .stale => some "arbitrary" | .version p => some (token p)
def expected (patched : Bool) (statBody body : Payload) (url : Url) :=
  if patched then Unit25.serveSnapshot (fun _ => token body) (requested url) (bytes body)
  else Unit25.serveSeparateReads (requested url) (token statBody) (bytes body)

theorem hash_instantiation (hash : List UInt8 → String) (vectors : ∀ p, hash (bytes p) = token p)
    (statBody body : Payload) (url : Url) :
    Unit25.serveSnapshot hash (requested url) (bytes body) = expected true statBody body url := by
  simp [Unit25.serveSnapshot,expected,vectors]
end FileVersionCertificate
