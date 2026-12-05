// Run the stock registration closures, disposer, registry, wrapper, and invoke
// body. The fixture supplies the evaluator and the plugin lifecycle callback.
const assert = require("node:assert/strict");
const {literal:q,oracle} = require("./oracle.cjs");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,root);
const host = file("extensions/cordis-host-runner/src/index.ts");
const guard = file("extensions/cordis-host-runner/src/guard.ts");
const names = ["normalizeHandler","cloneJson","hasPlainArrayPrototype","isPlainRecord","hasIntrinsicConstructor","isPlugin"];
const guardFns = load(declarations(guard,names),"({normalizeHandler,isPlugin})");
const errorDetails = load(declarations(host,["errorDetails"]),"errorDetails");
const Registry = load(declarations(file("extensions/cordis-host-runner/src/registry.ts"),["DynamicCordisRegistry"]),"DynamicCordisRegistry");
let register;
const Runner = methods(host,["startHost","invoke","retract"],{
  ...guardFns,errorDetails,Remote:()=>()=>{},createSandbox:(_id,api)=>api,
  evaluateHostCode:async api=>{register=api.handle;return ()=>{};},startHostHalf:async()=>undefined
});
const audit = oracle(out,"CordisInvokeObservations","CordisInvoke",[
  "open Lean HarnessSecurity.CordisInvoke",
  'private def slots (events : List Edit) := events.foldl edit (fun _ => none)',
  'private def records (present active : Bool) (events : List Edit) : Registry := fun k => if present && k == "p" then some (if active then some ⟨"r",slots events⟩ else none) else none',
  'private def status (s : Registry) (q : Input) (fails : List Nat) := match (complete s q (fun c => if fails.contains c.wrapper then none else some c.payload)).2 with | .ok _ => "ok" | .error reason => reason',
  'private def observe (s : Registry) (plugin run methodName : String) := match choose s ⟨plugin,run,methodName,.null⟩ with | .error e => e | .ok c => "call:" ++ toString c.wrapper'
]);
async function main() {
  const runner = new Runner();
  runner.registry = new Registry();
  runner.requireGroup = ()=>({});
  runner.resolved = {vmTimeoutMs:1};
  runner.ctx = {emit:()=>{}};
  runner.steerHostHandlerFailure = ()=>{};
  const plugin = {pluginId:"p"};
  const run = {pluginRunId:"r",handlers:new Map(),handlerDisposers:[]};
  const calls = [], events = [], disposers = [], wrappers = new Map();
  const failures = [];
  const value = {nested:["ok",3]};
  const history = ()=>"["+events.join(",")+"]";
  async function check(id,runId,name,present,active) {
    const snapshot="(records "+present+" "+active+" "+history()+")";
    const before = calls.length;
    const response = await runner.invoke(id,runId,name,value);
    const reached = calls.length > before;
    if (reached) {
      assert.equal(calls.length,before+1);
      assert.equal(calls[before][1],value);
      if (response.ok) assert.deepEqual(response.value,value);
      else assert.equal(response.code,"handler-error");
    } else assert.equal(response.ok,false);
    const actual = reached ? "call:"+calls[before][0] : response.code;
    audit.observe("observe "+snapshot+" "+[id,runId,name].map(q).join(" "),actual);
    audit.observe("status "+snapshot+" ⟨"+[id,runId,name].map(q).join(",")+",.null⟩ ["+failures.join(",")+"]",
      response.ok?"ok":response.code);
  }
  const checkSlots = ()=>{
    for (const k of ["","a","b"," ","shared"]) {
      const current = wrappers.get(run.handlers.get(k)) ?? 0;
      audit.observe("(slots "+history()+" "+q(k)+").getD 0",current);
    }
  };
  function add(key,callable,behavior="return",barrier,raw) {
    const ref=wrappers.size+1;
    const f=raw ?? (x=>{
      calls.push([ref,x]);
      if(behavior==="throw")throw new Error("fixture");
      if(behavior==="undefined")return undefined;
      return barrier ? barrier.then(()=>x) : x;
    });
    let disposer;
    try {disposer=register(key,callable?f:undefined);}
    catch(e){assert.ok(e instanceof Error);}
    const typed=typeof key==="string";
    const name=typed?"(some "+q(key)+")":"none";
    audit.observe("install "+name+" "+callable,disposer!==undefined);
    events.push(".register "+name+" "+callable+" "+ref);
    if(disposer) {
      if(behavior==="throw" || behavior==="undefined")failures.push(ref);
      wrappers.set(run.handlers.get(key),ref);
      disposers.push({key,ref,dispose:disposer});
    }
    checkSlots();
  }
  function release(i) {
    const d=disposers[i];d.dispose();
    events.push(".release "+q(d.key)+" "+d.ref);
    checkSlots();
  }
  await check("p","r","a",false,false);
  runner.registry.add(plugin);
  await check("p","r","a",true,false);
  assert.equal(await runner.startHost(plugin,"fixture",run),undefined);
  plugin.run=run;
  add(null,true); add("",true); add("a",false); add(" ",true); add("a",true);
  await check("p","r","a",true,true);
  add("a",true,"throw"); add("b",true);
  release(1); release(1); // Dispose the replaced a-wrapper twice.
  for(const id of ["p","other"])for(const rid of ["r","stale"])for(const key of ["a","b"," ","absent"]) {
    await check(id,rid,key,true,true);
  }
  release(2);
  await check("p","r","a",true,true);
  add("a",true,"undefined");
  await check("p","r","a",true,true);
  const shared=x=>x;
  add("shared",true,"return",undefined,shared);
  const oldIndex=disposers.length-1, previous=run.handlers.get("shared");
  add("shared",true,"return",undefined,shared);
  assert.notEqual(run.handlers.get("shared"),previous);
  release(oldIndex);
  let finish;
  const barrier = new Promise(resolve=>{finish=resolve;});
  add("b",true,"return",barrier);
  // Selection and handler entry happen synchronously. Keep the response pending
  // across both replacement and retraction of the original run object.
  const inFlight=check("p","r","b",true,true);
  assert.equal(calls.at(-1)[0],wrappers.size);
  add("b",true);
  await runner.retract(plugin);
  finish();
  await inFlight;
  for (const d of disposers) events.push(".release "+q(d.key)+" "+d.ref);
  checkSlots();
  await check("p","r","b",true,false);
  console.log("Cordis Host handler registration and dispatch:",audit.write(),"source observations");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
