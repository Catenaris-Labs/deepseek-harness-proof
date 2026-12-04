// Compare exact binary payloads and the parser mode selected after serialization.
// Numeric inputs come from their IEEE bits, not from V8's decimal spelling.
const assert=require("node:assert/strict");
const [, ,root,out]=process.argv;
const {literal,oracle}=require("./oracle.cjs");
const {term,leanString}=require("./pi-body-compare.cjs");
const dep=require("./pi-transport-dependency.cjs");
const {OpenAI}=require(dep(root,"openai"));
const u=require(dep(root,"undici"));
const checks=oracle(out,"PiWireObservations","PiJSONWire",["open PiJSONWire PiBody PiJSONNumber",
  "private def showBits (bits : Nat) := let n := exactNumber (bits % (2^63)); number (if bits ≥ 2^63 then ⟨-n.mantissa,n.exponent⟩ else n)"]);
function numeric(){
  const infinity=2047n<<52n, sign=1n<<63n;
  const cases=new Set([0n,1n,2n,(1n<<52n)-1n,1n<<52n,infinity-1n]);
  for(let e=1n;e<2047n;e+=11n)
    for(const offset of [-1n,0n,1n])cases.add((e<<52n)+offset);
  const bits=Buffer.alloc(8);
  for(const n of [0.1,0.3,1e-7,1e-6,1e20,1e21,1e22,Number.MAX_SAFE_INTEGER,1000000000000000100]){
    bits.writeDoubleBE(n);
    for(const offset of [-1n,0n,1n])cases.add(bits.readBigUInt64BE()+offset);
  }
  let seed=19n;
  for(let i=0;i<512;i++){seed=BigInt.asUintN(64,seed*6364136223846793005n+1n);cases.add(seed%infinity);}
  const signed=[...cases].flatMap(n=>[n,n+sign]);
  for(let start=0;start<signed.length;start+=24){
    const block=signed.slice(start,start+24);
    const native=block.map(n=>{bits.writeBigUInt64BE(n);return JSON.stringify(bits.readDoubleBE());});
    checks.observe("(#["+block.join(",")+"] : Array Nat).map showBits",native);
  }
  return signed.length;
}
async function sdk(){
  const openai=new OpenAI({apiKey:"offline-fixture",baseURL:"https://api.openai.com/v1"});
  const controls=Array.from({length:32},(_,i)=>String.fromCharCode(i)).join("");
  const rows=[
    ["z",1],["10","ten"],["2","two"],["00","padded"],["0","zero"],["4294967295","ordinary"],
    ["4294967294","last index"],["-0","ordinary"],["x",undefined],["nested",{stream:true}],
    ['unicode-😀',[controls,'"\\/😀é\u2028\u2029',null,undefined]],["exp",[1e21,1e-7,1e-6,0.1,-0]],
  ];
  const plain=Object.fromEntries(rows);
  // Build Lean's record from the creation order, before JS enumerates index keys.
  const original="(Value.obj ["+rows.map(([k,v])=>"("+leanString(k)+","+term(v)+")").join(",")+"])";
  for(const stream of [undefined,null,false,true,"true",1,{},[true]]){
    for(const alternate of [false,true]){
      const body={...plain,stream};
      let model="(Value.put "+original+' "stream" '+term(stream)+")";
      if(alternate){body.z=undefined;body["new"]="after";body["01"]="padded";
        model="(Value.put (Value.put (Value.put "+model+' "z" Value.undef) "new" (Value.str "after")) "01" (Value.str "padded"))';}
      const options={method:"post",path:"/responses",body,stream:true,__metadata:{streamFromBody:true}};
      const {req,url}=await openai.buildRequest(options);
      assert.equal(typeof req.body,"string");
      const request=new u.Request(url,{method:req.method,body:req.body,headers:req.headers});
      checks.observe("text "+model,req.body);
      checks.observe("hexBytes (text "+model+").toUTF8",Buffer.from(await request.arrayBuffer()).toString("hex"));
      checks.observe("parser "+model,options.stream);
    }
  }
  for(const k of ["0","00","-0","1","01","+1","1e2","4294967294","4294967295","４"," 2"]){
    const o={middle:1,[k]:2};
    checks.observe("(index "+literal(k)+").isSome",Object.keys(o)[0]===k);
  }
}
(async()=>{
  const numbers=numeric();
  await sdk();
  console.log("Pi JSON encoder:",numbers,"binary64 patterns;",checks.write(),"grouped SDK and numeric guards");
})().catch(e=>{console.error(e);process.exitCode=1;});
