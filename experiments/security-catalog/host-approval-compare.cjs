// Exercise the browser approval, the Web adapter, and the Host method together.
// The RPC fixture resolves the supplied agent ID; the real Host settles the browser response.
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,root);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:q,oracle} = require("./oracle.cjs");
const client = file("extensions/cordis-client-runner/src/client/orchestrator.ts");
const bridge = file("extensions/cordis-client-runner/src/client/index.ts");
const Page = load(declarations(client,["CordisRunOrchestrator"]),"CordisRunOrchestrator");
const source = file("extensions/cordis-host-runner/src/index.ts");
const Runner = methods(source,[...new Set([...require("./host-settlement-compare.cjs").runnerMethods,"define","run","runHostHalf","getClientCode","activate","startFresh","retract","failAttempt","diagnostic","resolvePlan","owned","createAttempt","runResponse"])],{
  precheckCode:load(declarations(file("extensions/cordis-host-runner/src/sandbox.ts"),["precheckCode"]),"precheckCode"),
  missingFor:load(declarations(source,["missingFor"]),"missingFor"),brandString:s=>s, missingPluginMessage:id=>"missing "+id, Remote:()=>()=>{}
});
const reg = file("extensions/cordis-host-runner/src/registry.ts");
const Registry = load(declarations(reg,["DynamicCordisRegistry"]),"DynamicCordisRegistry",{brandString:s=>s});
const adapter = only(bridge,n=>ts.isPropertyAssignment(n) && n.name.getText()==="runHostHalf");
const reader = only(bridge,n=>ts.isPropertyAssignment(n) && n.name.getText()==="getClientCode");
const resolver = only(bridge,n=>ts.isPropertyAssignment(n) && n.name.getText()==="resolveRequestRun");
const definitions = [
  'open HarnessSecurity.HostApproval',
  'private def entry {α : Type} (key : String) (v : Option α) := fun (k : String) => if k = key then v else none',
  'private def sel (s : Selection) := #[s.agent,s.plugin,s.pkg,s.mode]',
  'private def callView (c : Call) := sel c.toSelection ++ #[c.request,toString c.future]',
  'private def loadView (a : Load) := #[a.agent,a.plugin,a.pkg,a.runId,a.name,a.code]',
  'private def installed (owner runId pkg name code : String) : String → Option Installed := entry "plugin-A" (some ⟨owner,some ⟨runId,pkg⟩,entry pkg (some ⟨name,some code⟩)⟩)',
  'private def startedView (a : Started) := #[a.pkg,a.runId,toString a.startedHere]',
  'private def effect (a : Activation) := sel a.call.toSelection ++ #[a.call.request,a.runId,toString a.attaching,toString a.grantVersion,toString a.grantFuture]'
];
const check = oracle(out,"HostApprovalObservations","HostApproval",definitions);
const opt = (v,f=q) => v===undefined?"none":"(some "+f(v)+")";
const sel = r=>"⟨"+[r.agentId,r.pluginId,r.packageId,r.mode].map(q).join(",")+"⟩";
const flags = ["normal","closed-page","busy-page","already-settled","superseded","startup","owner-changed","package-removed","attached","replacing","host-failure"];
async function compare(mode, future, flag, automatic=false) {
  const runner = new Runner(), registry = new Registry(), calls=[], effects=[], started=[], loaded=[];
  const pkg={name:"pkg",purpose:"fixture",packageId:"pkg-A",hostCode:"fixture",clientCode:"fixture"};
  const plugin={pluginId:"plugin-A",sessionId:"agent-A",currentPackageId:mode==="update"?"previous":undefined,
    packages:new Map([[pkg.packageId,pkg]]),approvedClientPackages:new Set(),clientVersionUpdatesApproved:false};
  let writes=[], granting=false;
  Object.defineProperty(plugin,"clientVersionUpdatesApproved",{get:()=>granting,set:value=>{writes.push("future");granting=value;}});
  if(automatic) plugin.approvedClientPackages.add(pkg.packageId);
  plugin.approvedClientPackages.add = function(id){writes.push(id);return Set.prototype.add.call(this,id);};
  registry.add(plugin);
  Object.assign(runner,{registry,starting:new Map(),rootCtx:{get:()=>undefined}});
  const agent={id:plugin.sessionId};
  let emitted;
  runner.ctx={emit:(topic,row)=>{if(topic==="cordis/request-run") emitted=row;}};
  await runner.run(agent,plugin.pluginId,pkg.packageId,mode);
  const id=emitted.requestId;
  const runId=plugin.latestRun.pluginRunId;
  runner.startHost=async(_plugin,code)=>{
    assert.equal(code,pkg.hostCode);
    return flag==="host-failure"?{message:"fixture load failure"}:undefined;
  };
  runner.activate=async(plan,request,attach,attempt)=>{
    effects.push([plan.plugin.sessionId,plan.plugin.pluginId,plan.definition.packageId,plan.mode,request,attempt.pluginRunId,
      String(attach),String(writes.includes(plan.definition.packageId)),String(writes.includes("future"))]);
    const result=await Runner.prototype.activate.call(runner,plan,request,attach,attempt);
    if(result.ok) started.push([result.packageId,result.pluginRunId,String(result.startedHere)]);
    return result;
  };
  const ctx={remote:{dynamicCordisRunner:{runHostHalf:async(agentId,pluginId,packageId,m,request,extend)=>{
    calls.push([agentId,pluginId,packageId,m,request,String(extend)]);
    const value=await runner.runHostHalf({id:agentId},pluginId,packageId,m,request,extend);
    return {ok:true,value};
  },getClientCode:async(agentId,pluginId,run)=>({ok:true,value:runner.getClientCode({id:agentId},pluginId,run)})}}};
  const start=load("const forward = "+adapter.initializer.getText(),"forward",{ctx});
  const acknowledgements=[];
  ctx.remote.dynamicCordisRunner.resolveRequestRun=async(key,response)=>{
    const ack=await runner.resolveRequestRun(key,response);
    acknowledgements.push({key,response,ack});
    return {ok:true,value:ack};
  };
  const resolve=load("const forward = "+resolver.initializer.getText(),"forward",{ctx});
  const read=load("const forward = "+reader.initializer.getText(),"forward",{ctx});
  const page=new Page({host:{runHostHalf:start,getClientCode:read,
    resolveRequestRun:resolve},runner:{load:async row=>{
      loaded.push([row.agentId,row.pluginId,row.packageId,row.pluginRunId,row.name,row.code]);
      return {ok:true,pluginRunId:row.pluginRunId};
    }}});
  if(!automatic) page.open(emitted);
  switch(flag) {
    case "closed-page": page.close(id);break;
    case "busy-page": page.inFlight.set(plugin.pluginId,Promise.resolve());break;
    case "already-settled": registry.claimRequest(id);break;
    case "superseded": plugin.latestRun={...plugin.latestRun,pluginRunId:"new-run"};break;
    case "startup": runner.starting.set(plugin.pluginId,Promise.resolve());break;
    case "owner-changed": plugin.sessionId="other-agent";break;
    case "package-removed": plugin.packages.delete(pkg.packageId);break;
    case "attached": plugin.run={pluginRunId:runId,packageId:pkg.packageId,handlerDisposers:[]};break;
    case "replacing": plugin.run={pluginRunId:"previous-run",packageId:"previous",handlerDisposers:[]};break;
  }
  const row=automatic?emitted:page.requests.get(id), t=registry.peekRequest(id), a=plugin.latestRun;
  const init="haState"+definitions.length, browser="haPage"+definitions.length;
  const entry=(key,v)=>"(entry "+q(key)+" "+v+")";
  const p="(some ⟨"+q(plugin.sessionId)+","+opt(plugin.currentPackageId)+","+
    entry(pkg.packageId,plugin.packages.has(pkg.packageId)?"(some ⟨true,"+automatic+"⟩)":"none")+",false⟩)";
  const ticket=opt(t,v=>"⟨"+[v.pluginId,v.packageId,v.mode,v.pluginRunId].map(q).join(",")+","+v.requiresApproval+"⟩");
  definitions.push("private def "+init+" : Host := ⟨"+entry(plugin.pluginId,p)+
    ",(fun k => k == "+q(plugin.pluginId)+" && "+runner.starting.has(plugin.pluginId)+"),"+entry(id,ticket)+","+
    entry(plugin.pluginId,opt(a,v=>"⟨"+q(v.pluginRunId)+","+q(v.status)+"⟩"))+","+entry(plugin.pluginId,opt(plugin.run?.pluginRunId))+"⟩");
  const busy=" (fun k => k == "+q(plugin.pluginId)+" && "+page.inFlight.has(plugin.pluginId)+") ";
  const rowTerm=r=>"⟨"+sel(r)+","+r.requiresApproval+"⟩";
  const choice=automatic?"pageOpen "+rowTerm(row)+busy+q(id):
    "page "+entry(id,opt(row,rowTerm))+busy+q(id)+" "+future;
  definitions.push("private def "+browser+" := "+choice);
  const prior=opt(plugin.run,r=>"⟨"+q(r.pluginRunId)+","+q(r.packageId)+"⟩");
  if(automatic) {
    page.open(emitted);
    await page.inFlight.get(plugin.pluginId);
  } else await page.approve(id,future);
  check.observe("("+browser+".map callView).toList.toArray",calls);
  check.observe("(("+browser+" >>= host "+init+").map effect).toList.toArray",effects);
  const activate="startFresh a "+q(pkg.packageId)+" "+prior+" true "+(flag==="host-failure");
  check.observe("(("+browser+" >>= host "+init+" >>= fun a => "+activate+").map startedView).toList.toArray",started);
  const after="(installed "+[plugin.sessionId,plugin.run?.pluginRunId??"",plugin.run?.packageId??"",pkg.name,pkg.clientCode].map(q).join(" ")+")";
  check.observe("(("+browser+" >>= host "+init+" >>= fun a => "+activate+" >>= fun result => clientLoad "+after+
    " a.call.agent a.call.plugin result.runId).map loadView).toList.toArray",loaded);
  if(loaded.length) {
    assert.equal(acknowledgements.length,1);
    const [{key,response,ack}]=acknowledgements;
    assert.equal(key,id);
    assert.ok(response.ok && ack.accepted);
    assert.equal(response.pluginRunId,runId);
    assert.equal(plugin.currentPackageId,pkg.packageId);
    assert.equal(plugin.nextPackageId,undefined);
    assert.equal(registry.peekRequest(id),undefined);
  }
  assert.equal(writes.length,effects.length===0 || automatic?0:future?2:1);
}
(async()=>{
  for(const mode of ["run","update"]) for(const future of [false,true]) for(const flag of flags) await compare(mode,future,flag);
  for(const mode of ["run","update"]) for(const flag of flags.filter(f=>f!=="closed-page")) await compare(mode,false,flag,true);
  const writer=new Runner();
  writer.registry=new Registry();
  let pluginId;
  const writes=[];
  for(const [name,code] of [["first","return 1"],["second","return 2"],["first",""]]) {
    const receipt=writer.define({name,purpose:"fixture",sessionId:"owner",code:{client:code},
      plugin:pluginId===undefined?{kind:"new",idPrefix:"test"}:{kind:"existing",pluginId}});
    pluginId=receipt.pluginId;
    writes.push("⟨"+q(receipt.packageId)+","+q(name)+",some "+q(code)+"⟩");
    const table=writer.registry.get(pluginId).packages;
    for(const key of [...table.keys(),"absent"]) {
      const found=table.get(key);
      check.observe("((definitionAt ["+writes.join(",")+"] "+q(key)+").map (fun d => #[d.id,d.name,d.clientCode.getD \"\"])).toList.toArray",
        found?[[found.packageId,found.name,found.clientCode]]:[]);
    }
  }
  const readRunner = new Runner(), registry = new Registry();
  readRunner.registry = registry;
  const plugin={pluginId:"read-plugin",sessionId:"read-owner",packages:new Map(),run:undefined};
  for(const active of [undefined,"run-1","run-2"]) for(const code of [undefined,"","source"]) {
    plugin.run=active===undefined?undefined:{pluginRunId:active,packageId:"read-package"};
    plugin.packages.set("read-package",{name:"read-name",clientCode:code});
    registry.add(plugin);
    const state="(entry "+q(plugin.pluginId)+" (some ⟨"+q(plugin.sessionId)+","+
      opt(plugin.run,r=>"⟨"+q(r.pluginRunId)+","+q(r.packageId)+"⟩")+",entry "+q("read-package")+
      " (some ⟨"+q("read-name")+","+opt(code)+"⟩)⟩))";
    for(const agent of ["read-owner","other"]) {
      let views=[];
      try {
        const v=readRunner.getClientCode({id:agent},plugin.pluginId,"run-1");
        views=[[agent,v.pluginId,v.packageId,v.pluginRunId,v.name,v.code]];
      } catch(e) {
        assert.match(e.message,/missing|not running|no Client half/);
      }
      check.observe("((clientLoad "+state+" "+q(agent)+" "+q(plugin.pluginId)+' "run-1").map loadView).toList.toArray',views);
    }
  }
  console.log("Host package approval:",check.write(),"page, activation and Client source observations");
})().catch(e=>{console.error(e);process.exitCode=1;});
