// Invoke the public page-side startUserRun and its Web adapter. Record the
// original Host action, including reuse of an already published promise.
const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,root);
const {literal:q,oracle}=require("./oracle.cjs");
const source=file("extensions/cordis-host-runner/src/index.ts");
const pageFile=file("extensions/cordis-client-runner/src/client/orchestrator.ts");
const bridge=file("extensions/cordis-client-runner/src/client/index.ts");
const registryFile=file("extensions/cordis-host-runner/src/registry.ts");
const Registry=load(declarations(registryFile,["DynamicCordisRegistry"]),"DynamicCordisRegistry");
const Page=load(declarations(pageFile,["CordisRunOrchestrator"]),"CordisRunOrchestrator");
const Runner=methods(source,[...require("./host-settlement-compare.cjs").runnerMethods,"runHostHalf","resolvePlan","owned",
  "createAttempt","activate","startFresh","getClientCode","injectUserRunOutcome","injectUserContext"],{
  Remote:()=>()=>{},brandString:s=>s,missingPluginMessage:id=>"missing "+id,
  missingFor:load(declarations(source,["missingFor"]),"missingFor")
});
const defs=[
  "open HarnessSecurity.HostPanel HarnessSecurity.HostSettlement HarnessSecurity.HostApproval",
  'private def panelView (p : Plan) := #[p.selected.agent,p.selected.plugin,p.selected.pkg,p.selected.mode,p.attempt,toString p.reuseLatest,toString p.attaching,toString p.grantPackage,toString p.joinStarting]',
  'private def directView : Change → Array String | .commit p => #[p] | _ => #[]'
];
const check=oracle(out,"HostPanelObservations","HostPanel",defs);
const opt=s=>s===undefined?"none":"(some "+q(s)+")";
async function compare(mode,client,flag) {
  const runner=new Runner(), registry=new Registry();
  const owner=flag==="other-owner"?"other":"owner", current=flag==="wrong-mode"?(mode==="run"?"old":undefined):(mode==="run"?undefined:"old");
  const has=flag!=="missing-package",exists=flag!=="missing-plugin";
  const pkg={packageId:"target",name:"fixture",hostCode:"return 1",clientCode:client?"return 2":undefined};
  const plugin={pluginId:"plugin",sessionId:owner,currentPackageId:current,
    packages:new Map(has?[["target",pkg]]:[]),approvedClientPackages:new Set(["prior"]),clientVersionUpdatesApproved:mode==="update"};
  if(exists) registry.add(plugin);
  const pending=flag==="pending",busy=flag==="page-busy",joining=flag==="host-busy";
  if(pending) registry.armRequest("prior-ask",{pluginId:"plugin"});
  const installed=["attached","latest-changed","other-package","host-busy"].includes(flag);
  if(installed) {
    plugin.run={packageId:flag==="other-package"?"old":"target",pluginRunId:"installed",handlerDisposers:[]};
    plugin.latestRun={pluginRunId:flag==="latest-changed"?"prior-run":"installed",packageId:plugin.run.packageId,
      host:{status:"running"},client:{status:"pending"}};
  }
  const run=plugin.run,latest=plugin.latestRun;
  const calls=[],fresh=[],starts=[],commits=[],writes=[];
  const priorFuture=plugin.clientVersionUpdatesApproved;
  Object.defineProperty(plugin,"clientVersionUpdatesApproved",{get:()=>priorFuture,set:()=>{throw Error("unexpected plugin-wide write");}});
  plugin.approvedClientPackages.add=function(key){writes.push(key);return Set.prototype.add.call(this,key);};
  runner.registry=registry; runner.ctx={emit:()=>{}}; runner.rootCtx={get:()=>undefined};
  runner.starting=new Map(joining?[["plugin",Promise.resolve({ok:true,packageId:"target",pluginRunId:"installed",startedHere:false,waitingFor:[]})]]:[]);
  runner.startHost=async()=>undefined;
  const startFresh=runner.startFresh;
  runner.startFresh=function(...args){fresh.push(true);return startFresh.apply(this,args);};
  const activate=runner.activate;
  runner.activate=function(plan,id,attach,attempt) {
    assert.equal(id,undefined);
    starts.push(["owner",plan.plugin.pluginId,plan.definition.packageId,plan.mode,attempt.pluginRunId,String(attempt===latest),
      String(attach),String(writes.includes(pkg.packageId)),String(runner.starting.has(plan.plugin.pluginId))]);
    return activate.apply(this,arguments);
  };
  let settlement, observedCommit;
  const commit=runner.commitActivation;
  runner.commitActivation=function(p,r){commits.push(r.packageId);return commit.apply(this,arguments);};
  const remote={
    runHostHalf:async(agent,pluginId,packageId,verb,id,future)=>{
      calls.push([agent,pluginId,packageId,verb,id,future]);
      return {ok:true,value:await runner.runHostHalf({id:agent},pluginId,packageId,verb,id,future)};
    },
    getClientCode:async(agent,pluginId,runId)=>({ok:true,value:runner.getClientCode({id:agent},pluginId,runId)}),
    settleUserRun:async(agent,pluginId,resolution)=>{
      const a=plugin.run;
      settlement="directSettle (fun _ => some "+q(owner)+") (fun _ => some ⟨⟨"+q(a.pluginRunId)+","+q(a.packageId)+
        "⟩,none⟩) ⟨"+[agent,pluginId,"target",mode].map(q).join(",")+"⟩ (.success "+q(resolution.pluginRunId)+")";
      const n=commits.length;
      const result=await runner.settleUserRun({id:agent},pluginId,resolution);
      observedCommit=commits.slice(n);
      return {ok:true,value:result};
    }
  };
  const ctx={remote:{dynamicCordisRunner:remote}}, host={};
  for(const key of Object.keys(remote)){
    const adapter=only(bridge,n=>ts.isPropertyAssignment(n)&&n.name.getText()===key);
    host[key]=load("const forward="+adapter.initializer.getText(),"forward",{ctx});
  }
  const page=new Page({host,runner:{load:async row=>({ok:true,pluginRunId:row.pluginRunId})}});
  if(busy) page.inFlight.set("plugin",Promise.resolve());
  await page.startUserRun({agentId:"owner",pluginId:"plugin",packageId:"target",mode,hasClientHalf:client});
  assert.deepEqual(calls,busy?[]:[["owner","plugin","target",mode,null,false]]);
  const lookup=has?'(fun k => if k = "target" then some ⟨'+client+',false⟩ else none)':'(fun _ => none)';
  const plugins=exists?'(fun k => if k = "plugin" then some ⟨'+q(owner)+','+opt(current)+','+lookup+','+priorFuture+'⟩ else none)':'(fun _ => none)';
  const previous=run?'(some ⟨'+q(run.pluginRunId)+','+q(run.packageId)+'⟩)':'none';
  const term='plan '+plugins+' ⟨"owner","plugin","target",'+q(mode)+'⟩ '+busy+' '+pending+' '+joining+' '+previous+' '+opt(latest?.pluginRunId)+' "run-1"';
  check.observe("(("+term+").map panelView).toList.toArray",starts);
  check.observe("(("+term+").map (fun p => !(startSource p == .existing))).getD false",fresh.length>0);
  if(settlement) check.observe("directView ("+settlement+")",observedCommit);
  assert.equal(plugin.approvedClientPackages.has("prior"),true);
  assert.equal(plugin.approvedClientPackages.has("target"),writes.length>0);
}
function compareButtons() {
  const jsx=ts.createSourceFile("Panel.tsx",file("extensions/ui-cordis/src/client/CordisPanel.tsx").getFullText(),
    ts.ScriptTarget.Latest,true,ts.ScriptKind.TSX);
  const packageOf=load(declarations(file("extensions/ui-cordis/src/client/status.ts"),["packageOf"]),"packageOf");
  const handlers=[];
  function visit(node) {
    if(ts.isCallExpression(node) && node.expression.getText()==="onRun") {
      let parent=node.parent;
      while(parent && !ts.isJsxAttribute(parent)) parent=parent.parent;
      assert.equal(parent?.name.getText(),"onClick");
      handlers.push(parent.initializer.expression.getText());
    }
    ts.forEachChild(node,visit);
  }
  visit(jsx);
  const names=["selected","switchPackage","active","retry","rollback"];
  assert.equal(handlers.length,names.length);
  for(const current of [undefined,"selected","current"]) for(const client of [false,true]) {
    const listed={agentId:"owner",currentPackageId:current,packages:[
      {packageId:"selected",hasClientHalf:client},{packageId:"active",hasClientHalf:true},
      {packageId:"next",hasClientHalf:!client},{packageId:"current",hasClientHalf:true}]};
    const env={listed,pluginId:"plugin",selectedPackageId:"selected",selectedPackage:packageOf(listed,"selected"),
      activePackage:packageOf(listed,"active"),nextPackageId:"next",currentPackageId:current,packageOf};
    env.runMode=load("const mode="+decl(jsx,"runMode").initializer.getText(),"mode",env);
    for(const [i,code] of handlers.entries()) {
      if(current===undefined && names[i]==="rollback") continue;
      let packet;
      const onRun=value=>{packet=value;};
      const runAction=(id,fn)=>{assert.equal(id,"plugin");return fn();};
      load("const click="+code,"click",{...env,onRun,runAction})();
      assert.deepEqual(Object.keys(packet),["agentId","pluginId","packageId","mode","hasClientHalf"]);
      const state="(⟨"+["owner","plugin","selected","selected","active","next"].map(q).join(",")+","+
        opt(current)+","+client+","+!client+","+(packageOf(listed,current)?.hasClientHalf===true)+"⟩ : Inventory)";
      const button="."+names[i];
      check.observe('(let s := buttonSelection '+button+' '+state+'; #[s.agent,s.plugin,s.pkg,s.mode,toString (buttonHasClient '+button+' '+state+')])',
        [packet.agentId,packet.pluginId,packet.packageId,packet.mode,String(packet.hasClientHalf)]);
    }
  }
}
(async()=>{
  compareButtons();
  const reg=new Registry(), entries=new Map();
  for(const [action,id,plugin] of [["arm","first","A"],["arm","other","B"],["arm","second","A"],["arm","first","B"],
    ["claim","other"],["claim","first"],["claim","second"]]) {
    if(action==="arm") {reg.armRequest(id,{pluginId:plugin});entries.set(id,plugin);}
    else {reg.claimRequest(id);entries.delete(id);}
    const rows=[...entries].map(([key,p])=>"⟨"+q(key)+",⟨"+q(p)+',"pkg","run","id",true⟩⟩').join(",");
    for(const key of ["A","B"]) check.observe("(pendingFor ["+rows+"] "+q(key)+").toList.toArray",
      reg.pendingRequestFor(key)===undefined?[]:[reg.pendingRequestFor(key)]);
  }
  for(const mode of ["run","update"]) for(const client of [false,true]) for(const flag of [
    "normal","page-busy","pending","other-owner","missing-plugin","missing-package","wrong-mode","attached","other-package","latest-changed","host-busy"
  ]) await compare(mode,client,flag);
  console.log("Direct panel:",check.write(),"source comparisons");
})().catch(e=>{console.error(e);process.exitCode=1;});
