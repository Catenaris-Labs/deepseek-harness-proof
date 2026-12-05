// Fixed source handlers and registry. The fixture controls when the awaited
// settlement returns, so a second call can arrive before the first responds.
const assert = require("node:assert/strict");
const {literal:q,oracle} = require("./oracle.cjs");
const fixture = require("./source-fixture.cjs");
const runnerMethods = ["resolveRequestRun","settleUserRun","settleActivation","commitActivation","retract",
  "runResponse","announceResolved","steerRunOutcome","failAttempt","diagnostic","cancelPending"];

function instrument(runner) {
  const effects=[];
  for (const [name,tag] of [["commitActivation","commit"],["retract","retract"]]) {
    const original=runner[name];
    runner[name]=function(plugin,run) {
      const id=tag==="commit"?run.packageId:plugin.run.pluginRunId;
      effects.push([tag,id]);
      return original.apply(this,arguments);
    };
  }
  return effects;
}

async function compare(compiler,root,out) {
  const {file,load,declarations,methods}=fixture(compiler,root);
  const source=file("extensions/cordis-host-runner/src/index.ts");
  const Registry=load(declarations(file("extensions/cordis-host-runner/src/registry.ts"),["DynamicCordisRegistry"]),
    "DynamicCordisRegistry",{brandString:s=>s});
  const Runner=methods(source,runnerMethods,{Remote:()=>()=>{},
    missingFor:load(declarations(source,["missingFor"]),"missingFor")});
  const definitions=[
    "open HarnessSecurity.HostSettlement HarnessSecurity.HostApproval",
    'private def ticket : Ticket := ⟨"plugin","pkg","run","current",true⟩',
    'private def runs (a : Option Active) : Runs := fun k => if k = "plugin" then a else none',
    'private def effects : Change → Array (Array String) | .commit p => #[#["commit",p]] | .retract r => #[#["retract",r]] | .keep => #[]',
    'private def view (c : Option Claim) := c.map (fun x => effects x.effect) |>.getD #[]',
    'private def slot (present : Bool) : Option Ticket := if present then some ticket else none'
  ];
  const check=oracle(out,"HostSettlementObservations","HostSettlement",definitions);
  const opt=x=>x===undefined?"none":"(some "+q(x)+")";
  const replyTerm=r=>r.ok?"(.success "+q(r.pluginRunId)+")":
    "(.failure "+q(r.reason)+" "+opt(r.pluginRunId)+" "+opt(r.startedHere)+")";
  function build(active,ownership) {
    const runner=new Runner();
    runner.registry=new Registry();
    runner.rootCtx={get:()=>undefined};
    runner.ctx={emit:()=>{}};
    const plugin={pluginId:"plugin",currentPackageId:"old",
      nextPackageId:"pkg",latestRun:{pluginRunId:"current",host:{status:"running"},client:{status:"pending"}}};
    if(active!==undefined) plugin.run={pluginRunId:active,packageId:"pkg",startedForRequest:ownership,handlerDisposers:[]};
    runner.registry.add(plugin);
    return {runner,plugin,changes:instrument(runner)};
  }
  const ticket={pluginId:"plugin",packageId:"pkg",pluginRunId:"current",mode:"run",requiresApproval:true,agentId:"owner"};
  function snapshot(run) {
    return run?"(runs (some ⟨⟨"+q(run.pluginRunId)+","+q(run.packageId)+"⟩,"+opt(run.startedForRequest)+"⟩))":"(runs none)";
  }
  const replies=[{ok:true,pluginRunId:"current"},{ok:true,pluginRunId:"stale"},{ok:false,reason:"rejected"},
    {ok:false,reason:"host-half-failed"},{ok:false,reason:"client-half-failed",pluginRunId:"current",startedHere:true},
    {ok:false,reason:"client-half-failed",pluginRunId:"current",startedHere:false},
    {ok:false,reason:"client-half-failed",pluginRunId:"current"},{ok:false,reason:"client-half-failed",pluginRunId:"stale"}];
  for(const pending of [false,true]) for(const [active,owner] of [[undefined,undefined],["current","ask"],["current",undefined],["current","earlier"],["stale","ask"]]) {
    for(const r of replies) {
      const {runner,plugin,changes}=build(active,owner);
      if(pending) runner.registry.armRequest("ask",ticket);
      const term='answer "ask" (slot '+pending+") "+snapshot(plugin.run)+" "+replyTerm(r);
      const result=await runner.resolveRequestRun("ask",r);
      check.observe("("+term+").isSome",result.accepted);
      check.observe("view ("+term+")",changes);
      check.observe('('+String(pending)+' && ('+term+').isNone)',runner.registry.peekRequest("ask")!==undefined);
      if(changes.some(([tag])=>tag==="commit")) {
        assert.equal(plugin.currentPackageId,"pkg"); assert.equal(plugin.nextPackageId,undefined);
        assert.equal(plugin.run.startedForRequest,undefined);
      }
    }
  }
  // Record the source claim sequence with two keys, cancellation, rearming and
  // retries. Stop the first accepted reply at the async boundary.
  const {runner,plugin}=build("current","ask");
  const original=runner.settleActivation;
  let release;
  const barrier=new Promise(resolve=>{release=resolve;});
  let entered=0;
  runner.settleActivation=async function(...args) {
    entered++;
    const result=await original.apply(this,args);
    await barrier;
    return result;
  };
  const events=[], invocations=[];
  function arm(key) {
    runner.registry.armRequest(key,ticket);
    events.push("⟨"+q(key)+",.arm ticket⟩");
  }
  function respond(key,r) {
    const before=entered;
    const active=snapshot(plugin.run);
    invocations.push({key,promise:runner.resolveRequestRun(key,r),claimed:entered>before});
    events.push("⟨"+q(key)+",.reply "+active+" "+replyTerm(r)+"⟩");
  }
  arm("ask"); respond("ask",replies[1]); respond("ask",replies[0]); respond("ask",replies[0]);
  arm("other"); runner.cancelPending("plugin","fixture cancellation"); events.push('⟨"other",.cancel⟩');
  respond("other",replies[2]); arm("ask"); respond("ask",replies[2]); respond("ask",replies[3]);
  release();
  const acks=await Promise.all(invocations.map(i=>i.promise));
  assert.deepEqual(acks.map(a=>a.accepted),invocations.map(i=>i.claimed));
  for(const key of ["ask","other"]) {
    check.observe("claims "+q(key)+" none ["+events.join(",")+"]",
      invocations.filter(i=>i.key===key && i.claimed).length);
  }
  console.log("Host settlement:",check.write(),"source comparisons");
}
module.exports={runnerMethods};
if(require.main===module) compare(...process.argv.slice(2)).catch(e=>{console.error(e);process.exitCode=1;});
