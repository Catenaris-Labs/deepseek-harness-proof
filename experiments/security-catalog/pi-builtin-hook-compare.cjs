const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {oracle,literal} = require("./oracle.cjs");
const {initialize, names, transform} = require("./pi-builtin-hook-fixture.cjs")(compiler,root);
const check=oracle(out,"PiBuiltinHookObservations","PiBuiltinHooks",[`
open PiBuiltinHooks
def bucketSizes (paths failed : Array String) (event : String) :=
  ((buckets paths.toList (fun p => !failed.contains p) event).map List.length).toArray
`]);
const events=["session_start","before_agent_start","tool_call","turn_start","mcp_servers_change",
  "session_shutdown","before_provider_request","unregistered"];
async function observe(input,failedNames,fresh=false) {
  const {rows,paths,runner,failed,loaded}=await initialize(input,failedNames,fresh);
  if(fresh) {
    check.observe("(PiExtensions.selection stockPaths false [] stockRows).toArray",paths);
    check.observe("stockRows.toArray.map (fun e => #[e.path,e.source,e.scope,e.origin,toString e.enabled])",
      rows.map(r=>[r.path,r.metadata.source,r.metadata.scope,r.metadata.origin,String(r.enabled)]));
  }
  for(const event of events){
    const sizes=loaded.extensions.map(e=>e.handlers.get(event)?.length??0);
    assert.equal(runner.hasHandlers(event),sizes.some(n=>n>0));
    check.observe("bucketSizes "+literal(paths)+" "+literal(failed)+" "+literal(event),sizes);
  }

  const payload={tools:[{name:"read"}]};
  assert.equal(await transform(runner)(payload),payload);
}
(async()=>{
  await observe([],[],true);
  for(let mask=0;mask<2**names.length;mask++){
    const enabled=names.filter((_,i)=>mask & (1<<i));
    await observe(enabled.map(n=>"builtin:"+n),[]);
    await observe([...enabled].reverse().map(n=>"builtin:"+n).concat("builtin:missing"),["codemode","mcp"]);
  }
  await observe(["builtin:mcp","builtin:llama.cpp","builtin:mcp"],[]);
  console.log("Stock Pi factory registrations: "+check.write()+" native observations");
})().catch(err=>{console.error(err);process.exitCode=1;});
