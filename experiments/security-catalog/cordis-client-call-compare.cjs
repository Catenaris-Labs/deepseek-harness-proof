// Drive the pinned browser loader, evaluator, Client RPC gateway and HTTP caller
// into the stock Host fixture. Only trusted, fixed package bodies execute here.
const assert = require("node:assert/strict");
const {oracle,literal:q} = require("./oracle.cjs");
module.exports = function clientCalls(compiler,root,out,ui,utils,descriptor,defs,registry) {
  const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,root);
  const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const dir = "extensions/cordis-client-runner/src/client/";
  const evaluator=file(dir+"evaluator.ts"), runtime=file(dir+"runtime.ts"), index=file(dir+"index.ts");
  const evalNames=["TIMER_REDIRECT","DYNAMIC_CLIENT_REDIRECTS","closureTraps","harnessTrap","DynamicCordisStyles",
    "errorText","taggedConsole","isDynamicCordisPlugin","evaluateClientHalf"];
  const evaluation=load(declarations(evaluator,evalNames),"({evaluateClientHalf,DynamicCordisStyles})",{React:{}});
  const runnerOptions=only(index,n=>ts.isNewExpression(n)&&n.expression.getText()==="DynamicCordisPackageRunner").arguments[0];
  const bridge=runnerOptions.properties.find(p=>p.name.text==="invoke").initializer.getText();
  const buildBridge=load(declarations(index,["invokeFailure","invokeError","wireFailure"])+"\nconst make = ctx => ("+bridge+");","make");
  const browserFns=["invokeMethod","invokeSelected","invoke","prepareInvocation"];
  const Browser=methods(ui,browserFns,utils);
  const api=file("client/connection/src/client/rpc.ts");
  const makeRpc=load(declarations(api,["CHANNEL_PATTERN","ENDPOINT_SEGMENT_PATTERN","isRecord","parseConnectionResponse","assertTarget","createWebConnectionRpc"]),
    "createWebConnectionRpc",{brandString:x=>x,randomUuid:()=>"rpc-fixture"});
  const audit=oracle(out,"CordisClientCallObservations","CordisClientCall",[
    ...defs,registry,"open HarnessSecurity.CordisClientCall",
    'private def half (plugin runId : String) : HostApproval.Load := ⟨"agent",plugin,"pkg",runId,"fixture",""⟩'
  ]);
  const opt=v=>v===undefined?"none":"(some (readJson "+q(JSON.stringify(v))+"))";
  const strOpt=v=>v===undefined?"none":"(some "+q(v)+")";
  async function compare(owner,fetchRequest,invoked) {
    const requests=[];
    const rpc=makeRpc(async (route,init)=>{
      const path="/"+route;
      requests.push({path,verb:init.method,media:init.headers["content-type"],body:JSON.parse(init.body)});
      return fetchRequest(new Request("http://fixture.invalid"+path,init));
    });
    const browser=new Browser(), token={active:true,abort:new AbortController()};
    browser.ownerCtx={get:k=>{assert.equal(k,"connection");return {rpc};}};
    const invoke=buildBridge({remote:{dynamicCordisRunner:{invoke:(...xs)=>
      browser.invokeMethod({descriptor,token},undefined,{},xs)}}});
    let entryNo=0, facade;
    const resources=load(declarations(runtime,["moduleIdOf","settled","errorDetails"]),"({moduleIdOf,settled,errorDetails})");
    const Runner=methods(runtime,["load","mount","retract","teardown","enqueue","notify"],{
      ...evaluation,...resources,globalThis:{__ModuleLoader__:{load:m=>{facade=m.factory();}}}
    });
    const runner=new Runner();
    runner.env={invoke,modules:{invalidate:()=>{}},loader:{create:async()=>String(++entryNo),
      resolve:()=>({fiber:{inject:{},await:async()=>{},dispose:async()=>{}}}),remove:()=>{}}};
    runner.live=new Map();runner.queues=new Map();runner.failures=new Map();runner.changeListeners=new Set();
    runner.guardedSurface=(_pkg,_agent,plugin)=>plugin;
    const code="return (...xs) => host.call(...xs)";
    async function mount(pluginId,pluginRunId,ok=true) {
      const old=runner.live.get(pluginId)?.pkg.pluginRunId;
      const half={pluginId,pluginRunId,packageId:"pkg",name:"fixture",agentId:"agent",code:ok?code:"return null"};
      const result=await runner.load(half);
      const current=runner.live.get(pluginId)?.pkg.pluginRunId;
      audit.observe("pageLoad "+strOpt(old)+" "+q(pluginRunId)+" "+ok+" == "+strOpt(current),true);
      assert.equal(result.ok,old===pluginRunId || ok);
      return {half,call:facade};
    }
    async function retract(id,runId) {
      const old=runner.live.get(id)?.pkg.pluginRunId;
      runner.retract(id,runId);await runner.queues.get(id);
      audit.observe("pageRetract "+strOpt(old)+" "+q(runId)+" == "+strOpt(runner.live.get(id)?.pkg.pluginRunId),true);
    }
    async function observe(handle,...xs) {
      const before=invoked.length, n=requests.length;
      let returned=false;
      try {assert.equal(await handle.call(...xs),null);returned=true;}
      catch(error){if(error instanceof assert.AssertionError)throw error;assert.ok(error instanceof Error);}
      assert.equal(requests.length,n+1);
      assert.ok(invoked.length===before || invoked.length===before+1);
      assert.equal(returned,invoked.length===before+1);
      const h=handle.half, args="(half "+q(h.pluginId)+" "+q(h.pluginRunId)+") "+opt(xs[0])+" "+opt(xs[1]);
      const req="(request "+args+' "rpc-fixture")';
      const sent=requests[n];
      for(const [field,value] of [["path",sent.path],["verb",sent.verb],["media",sent.media]])audit.observe(req+"."+field,value);
      audit.observe(req+".body == some (readJson "+q(JSON.stringify(sent.body))+")",true);
      const call="(run .invoke true "+owner+" true true false (fields "+args+")).bind (CordisInvoke.fromPacket registry)";
      const expected=returned?"some (readJson "+q(JSON.stringify(invoked[before]))+")":"none";
      audit.observe("("+call+").map (fun c => c.payload) == "+expected,true);
    }
    const first=await mount("plugin","run"), reloaded=await mount("plugin","run");
    assert.equal(reloaded.call,first.call);
    const other=await mount("other","run");
    await observe(first,"fixture");await observe(first,"fixture",undefined);
    await observe(first,"fixture",null);await observe(first,"fixture",false);
    await observe(first,"fixture",{pluginId:"other",pluginRunId:"old",method:"elsewhere"});
    await observe(first,"fixture",["ok"],"ignored");await observe(first,undefined);await observe(first,7);
    await observe(first,"absent");await observe(other,"fixture");
    const stale=await mount("plugin","old");
    await retract("plugin","run");await observe(stale,"fixture");
    await observe(first,"fixture"); // Host registry still has run; the page record now has old.
    await retract("plugin","old");await observe(stale,"fixture");
    await mount("plugin","failed",false);
    // The stock callback closes over the load object and reads its fields on
    // each call. Exercise that read on a fixture-owned object.
    other.half.pluginId="plugin";other.half.pluginRunId="run";
    await observe(other,"fixture","call-time");
  }
  return {compare,write:()=>audit.write()};
};
