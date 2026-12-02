// Successful stock credential metadata reads. Values are synthetic, and both
// stores are in-memory fixtures. Check wire field names as well as their values.
const assert=require("node:assert/strict");
const [compiler,pi,dsh,out]=process.argv.slice(2);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const fixture=require("./source-fixture.cjs");
const ps=fixture(compiler,pi), ds=fixture(compiler,dsh);
const {literal,oracle}=require("./oracle.cjs");
const obs=oracle(out,"CredentialObservations","Credentials");
const localFile=ds.file("credentials/credentials-local/src/index.ts");
const controllerFile=ds.file("api/settings-controller/src/credentials.ts");
const Local=ds.methods(localFile,["describe"],{
  maskCredential:ds.load(ds.declarations(localFile,["maskCredential"]),"maskCredential")
});
const Controller=ds.methods(controllerFile,["describe"],{
  Remote:()=>{},parseRequest:(_m,_s,v)=>v,describeRequestSchema:{},credentialRef:x=>x,
  projectCredentialInfo:ds.load(ds.declarations(controllerFile,["projectCredentialInfo"]),"projectCredentialInfo")
});
const runtime=ps.methods(ps.file("coding-agent/src/core/runtime-credentials.ts"),["list"]);
const stores=ps.file("coding-agent/src/core/auth-storage.ts");
const units=s=>Array.from(s,c=>c.codePointAt(0));
const list=items=>"["+items.join(",")+"]";
function typedEntry(e) {
  const value=s=>s === undefined ? "none" : "(some "+list(units(s))+")";
  const fallback=e.fallback ? "(some ("+literal(e.fallback.source)+","+list(units(e.fallback.value))+"))" : "none";
  return "(⟨"+[value(e.file),value(e.env),fallback].join(",")+"⟩ : HarnessSecurity.Credentials.StoreEntry)";
}
async function dshDescribe(entries) {
  const keys=["FIRST","NEXT","FIRST"];
  let seq=0;
  const controller=new Controller();
  controller.provider=()=>({describe:async ref=>{
    const e=entries[seq++];
    const local=new Local();
    local.values=new Map(e.file === undefined ? [] : [[ref,e.file]]);
    local.inherited=()=>e.env;
    local.dotenvFallback=()=>e.fallback;
    const info=await local.describe(ref);
    return {...info,extraProviderField:"fixture-extra"};
  }});
  const result=await controller.describe(keys);
  const actual=Object.entries(result).map(([key,row])=>{
    const allowed=["configured","writable",...row.source === undefined ? [] : ["source"],...row.masked === undefined ? [] : ["masked"]];
    assert.deepEqual(Object.keys(row).sort(),allowed.sort());
    return [key,String(row.configured),String(row.writable),...(row.source === undefined ? [] : ["source",row.source]),
      ...(row.masked === undefined ? [] : ["masked",...units(row.masked).map(String)])];
  });
  const index="fun n _ => if n = 0 then "+typedEntry(entries[0])+" else if n = 1 then "+
    typedEntry(entries[1])+" else "+typedEntry(entries[2]);
  const term="HarnessSecurity.Credentials.response "+list(keys.map(literal))+" ("+index+")";
  const wire="fun (k,r) => ([k,toString r.configured,toString r.writable] ++ "+
    "(r.source.toList.flatMap fun s => [\"source\",s]) ++ "+
    "(r.preview.toList.flatMap fun v => \"masked\" :: v.map toString)).toArray";
  obs.observe("("+term+" |>.map ("+wire+")).toArray",actual);
}
async function piLists() {
  for(const [className,name] of [["AuthStorage","piStoredInfo"],["ReadOnlyAuthStorage","piReadOnlyInfo"]]) {
    const cls=only(stores,n=>ts.isClassDeclaration(n) && n.name?.text === className);
    const Store=ps.methods(cls,["list"]);
    for(const overrides of [[],[["new","one"]],[["alpha",""]],[["new","first"],["alpha","over"],["new","last"]]]) {
      for(const suffix of ["a","b"]) {
        const rows=[["alpha","oauth","synthetic-"+suffix],["beta","api_key","test-"+suffix]];
        const data=Object.fromEntries(rows.map(([id,type,value])=>[id,type === "oauth" ?
          {type,access:value,refresh:"fixture-refresh",expires:100} : {type,key:value}]));
        const store=new Store();
        store.load=()=>data; store.readLatestData=async()=>data;
        const overlay=new runtime();
        overlay.store=store; overlay.overrides=new Map(overrides);
        const actual=(await overlay.list()).map(entry=>{
          assert.deepEqual(Object.keys(entry).sort(),["providerId","type"]);
          return [entry.providerId,entry.type];
        });
        const row=([id,kind,value])=>"⟨"+[id,kind,value].map(literal).join(",")+"⟩";
        const term="HarnessSecurity.Credentials.piList "+name+" "+list(rows.map(row))+
          " "+list([...overlay.overrides].map(([id,value])=>row([id,"api_key",value])));
        obs.observe("("+term+").toArray",actual);
      }
    }
  }
}
(async()=>{
  const states=[{},{env:"hidden-a"},{fallback:{source:"home",value:"hidden-b"}},
    {env:"env",fallback:{source:"workspace",value:"hidden-c"}}];
  for(const raw of ["","x","k_short","plain".repeat(4),"🔐_"+ "🟢".repeat(19),
    "key-"+String.fromCharCode(0xd800).repeat(19),"key-"+String.fromCharCode(0xdfff).repeat(19)]) {
    states.push({file:raw,env:"also-present"});
  }
  for(let i=0;i<states.length;i++) {
    await dshDescribe([states[i],states[(i+1)%states.length],states[(i+2)%states.length]]);
  }
  await piLists();
  console.log("Recorded "+obs.write()+" complete credential views for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
