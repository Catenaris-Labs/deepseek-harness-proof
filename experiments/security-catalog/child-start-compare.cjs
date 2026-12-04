const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,methods,declarations,load} = require("./source-fixture.cjs")(compiler,dsh);
const {registry,session,setSandboxMode,Policy} = require("./policy-cache-fixture.cjs")(compiler,dsh);
const {literal:L,oracle} = require("./oracle.cjs");
const child=file("subagent/subagent/src/child-agent.ts"), manager=file("subagent/subagent/src/manager.ts");
const forkTree=file("subagent/subagent-fork-in-process/src/index.ts");
const completedTurnPrefix=load(declarations(forkTree,["completedTurnPrefix"]),"completedTurnPrefix");
const Fork=methods(forkTree,["prepareContinuable"],{completedTurnPrefix});
const Spawn=methods(file("subagent/subagent-spawn-in-process/src/index.ts"),["prepareContinuable"]);
const loop=file("core/agent-loop/src/index.ts");
const {Approval,File,Refusal}=require("./escalation-service-fixture.cjs")(compiler,dsh);
const permTree=file("interaction/permission-presets/src/index.ts"),storeTree=file("core/agent/src/index.ts");
const loadNamed=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
const perm=loadNamed(permTree,["applyPermissionEvent","AUTO_PRESET","AUTO_PRESET_SPEC","CUSTOM_PRESET"]);
const {setApprovalPolicy}=loadNamed(file("interaction/user-approval/src/index.ts"),["setApprovalPolicy"],
  {APPROVAL_POLICIES:["ask","never"]});
const Preset=methods(permTree,["pinInitialPermission","derive","resolve","specOf","permissionState"],{
  ...perm,setSandboxMode,setApprovalPolicy,RemoteError:Error});
const agentStore=methods(storeTree,["announce"]);
const hook=only(permTree,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0].text==="agent/created").arguments[1];
const createHook=load("function bind(){return "+hook.getText()+"}","bind");
const entries=JSON.parse(require("node:fs").readFileSync(require("node:path").join(out,"stock-presets.json"),"utf8"));
const bundle=b=>"⟨"+L(b.sandbox)+","+L(b.approval)+"⟩";
const catalog="["+Object.entries(entries).map(([k,b])=>"("+L(k)+","+bundle(b)+")").join(",")+"]";
const deps=["captureDelegatedPolicyOverrides","appendDelegatedPolicyOverrides"];
const delegated=load(declarations(child,deps),"({"+deps.join(",")+"})");
const maintenance=only(decl(loop,"initializeAgent"),n=>ts.isCallExpression(n)&&n.expression.getText()==="agent.runMaintenance").arguments[0];
const raceAbort=load(declarations(loop,["raceAbort"]),"raceAbort");
const publish=load("async function publish(agent,loopCtx,setup,signal) {const abort={signal}, id=agent.id;"+
  "const assertLive=()=>signal.throwIfAborted();let publication,detachAgent,detachSession,ready;"+
  "const stored=undefined,session=agent.session,callerSignal=undefined,onCallerAbort=()=>{},source='startup',dispose=()=>{};"+
  "return await agent.runMaintenance("+maintenance.getText()+");}","publish",{raceAbort});
const defs=["open ChildStart PolicyCache",
  'private def state (s : Option String) := s.getD "<unset>"'];
const audit=oracle(out,"ChildStartObservations","ChildStart",defs);
const opt=x=>x==null?"none":"(some "+L(x)+")";
const es=xs=>"(["+xs.map(e=>"⟨"+[e.type,e.data.mode??"",e.data.policy??""].map(L).join(",")+"⟩").join(",")+"] : List E)";
let cases=0;
async function run({fresh=true,named=false,structured=false,parentMode="read-only",hasApproval=true,stop,abortSetup,backend,earlyEnd=false,lateEnd=false}={}){
  const trace=[], abort=new AbortController(), release=Promise.withResolvers(), stopped=Promise.withResolvers();
  const error=Error("fixture stage did not return"), {mode,approval}=await registry();
  const parentSession=session("parent"), childSession=session("chosen");
  if(parentMode!==null)setSandboxMode(parentSession,parentMode);
  if(earlyEnd)parentSession.append("turn/end",{});
  const policy=Object.assign(new Policy(),{sandboxModeProjectionHandle:mode,defaultMode:"workspace-write",
    workspaceRoot:"/fixture",writableRootRegistrations:new WeakMap(),ctx:{get:()=>undefined}});
  let parentName=parentMode===null?undefined:"auto";
  const parent={id:"parent",session:parentSession,ctx:{get:k=>({permissionPresets:{current:s=>{
    assert.equal(s,parentSession);return parentName;}},sandboxPolicy:policy,approval:hasApproval?{}:undefined})[k]}};
  const initial=parentSession.snapshotEvents(),name=parentName;
  if(!backend){setSandboxMode(childSession,"workspace-write");childSession.append("approval/policy",{policy:"ask"});}
  let seed=childSession.snapshotEvents(),seedTerm=es(seed);
  const record=k=>{if(k===stop)throw error;trace.push(k);};
  const directory={set:async()=>{if(abortSetup==="directory"){stopped.resolve();await release.promise;}record("setDirectory");}};
  const ctx={get:k=>{assert.equal(k,"workingDirectory");record("directory");return directory;},
    on(){},sessions:{enter:()=>()=>{},announce:()=>record("sessionAnnounced")}};
  const agent={id:"chosen",session:childSession,ctx,runMaintenance:fn=>fn(),cancel(){}};
  const append=childSession.append;
  childSession.append=(type,data)=>{record(type);return append(type,data);};
  let pinsTerm, pinValues, prePinState;
  const service=new Preset(),initialState={preset:null,sandbox:null,approval:null,seeded:false};
  Object.assign(service,{presets:entries,autoAdmit:()=>{},defaultPreset:"workspace-write",
    permissionProjectionHandle:{stateOf:ss=>ss.snapshotEvents().reduce(perm.applyPermissionEvent,initialState)},
    ctx:{shell:{sandboxMode:"workspace-write"},approval:{config:{policy:"ask"}}}});
  const listener=createHook.call(service),store=new agentStore(),entry={agent,id:agent.id};
  store.store=new Map([[agent.id,entry]]);
  store.ctx={serial:async(_carrier,event,payload)=>{
    assert.equal(event,"agent/created");assert.equal(payload.agent,agent);
    if(!backend)return;
    const start=childSession.seq,state=service.permissionState(childSession);
    prePinState=state;
    pinsTerm="createdRows "+catalog+' true true ⟨"workspace-write","ask"⟩ "workspace-write" ⟨'+
      [opt(state.preset),opt(state.sandbox),opt(state.approval),state.seeded].join(",")+"⟩";
    const journal=childSession.append;childSession.append=append;
    try{listener(payload);}finally{childSession.append=journal;}
    pinValues=childSession.snapshotEvents().slice(start).map(e=>[e.type,e.data.mode??"",e.data.policy??""]);
  }};
  const owner={agents:{enter:a=>{assert.equal(a,agent);record("agentEnter");return ()=>{};},
    announce:async(...args)=>{if(stop==="agentAnnounce")throw error;await store.announce(...args);record("agentAnnounce");}}};
  const createHandle=async options=>{
    if(backend){
      for(const e of options.seed??[])append(e.type,e.data);
      seed=childSession.snapshotEvents();
      const submitted=(options.seed??[]).map(e=>[e.type,e.data.mode??"",e.data.policy??""]);
      audit.observe("("+seedTerm+".map (fun e => #[e.tag,e.mode,e.policy])).toArray",submitted);
    }
    return publish.call({appendUnstoredSuffix:async()=>{}},agent,owner,options.setup,options.signal);
  };
  owner.agents.create=owner.agents.resume=createHandle;
  const Manager=methods(manager,["startLocalNamed","materializeTracked","trackStartup"],{
    ...delegated,SessionLogOffset:x=>x,brandString:x=>x,randomUUID:()=>"run-id",
    resolveChildDepth:()=>1,resolveChildAgentOptions:()=>({}),snapshotSubagentDescriptor:v=>v,childSessionMeta:()=>({}),
    applyChildComposition:async()=>{if(abortSetup==="compose"){stopped.resolve();await release.promise;}record("compose");},attachStructuredRuntime:()=>{record("structured");return {};},
    observeLocalFailure:()=>{},requireLocalActivation:x=>x,createAgentMessage:()=>({content:[],source:{}}),agentAddress:()=>"",
    SubagentError:Error
  });
  const mgr=Object.assign(new Manager(),{ownerCtx:owner,ctx:{get:()=>undefined},materializations:new Set(),
    assertChildIdAvailable(){},assertAdmitting(){},resolveDirectory:async()=>{
      setSandboxMode(parentSession,"danger-full-access");parentName="danger-full-access";if(lateEnd)parentSession.append("turn/end",{});return "/fixture";},
    locks:{run:(_id,fn)=>fn()},materialize(inputs){return this.materializeTracked(inputs,()=>{});},
    runInfo:()=>({}),resident:{set:()=>record("resident")},host:{emitLifecycle:()=>record("subagentStart")},
    pathOf:()=>"",submitMaterialized:async()=>{assert.ok(trace.includes("subagentStart"));return "message";},
    receipt:()=>({}),rollbackUnpublished:async()=>{}});
  const composition={agentPreset:named?"fixture":undefined}, root=parent;
  const inputs={parent,childId:"chosen",delivery:"caller",signal:abort.signal,...composition,
    outputSchema:structured?{}:undefined};
  const prepare=async request=>{
    if(!backend)return {seed};
    seedTerm="(providerSeed "+(backend==="fork")+" "+es(request.parent.session.snapshotEvents())+")";
    return (backend==="fork"?new Fork():new Spawn()).prepareContinuable(request);
  };
  const execution=fresh?mgr.startLocalNamed(inputs,prepare,{root,ancestors:["parent"]},{name:"child"},undefined):
    mgr.materializeTracked({kind:"local",root,childId:"chosen",signal:abort.signal,composition,
      outputSchema:inputs.outputSchema},()=>{});
  if(abortSetup){await stopped.promise;abort.abort(error);}
  let failed=false;try{await execution;}catch(e){assert.equal(e,error);failed=true;}
  const atReturn=[...trace];
  if(abortSetup){release.resolve();await new Promise(resolve=>setImmediate(resolve));}
  assert.equal(failed,Boolean(stop||abortSetup));
  const cap="(captureAt "+opt(name)+" true "+hasApproval+" [] "+es(initial)+")";
  const term="returned "+[named,fresh,structured,cap,atReturn.length].join(" ");
  audit.observe("("+term+").toArray",atReturn);
  audit.observe("("+term+").contains \"agentEnter\"",atReturn.includes("agentEnter"));
  if(abortSetup){
    assert.ok(trace.includes("setDirectory"));assert.ok(!trace.includes("agentEnter"));
    audit.observe("(publication false true).toArray",trace.filter(x=>["agentEnter","agentAnnounce","resident","subagentStart"].includes(x)));
    audit.observe("("+term+").contains \"subagentStart\"",trace.includes("subagentStart"));
  }
  if(stop) {
    const whole="path "+[named,fresh,structured,cap].join(" ");
    audit.observe("(("+whole+").take (("+whole+").idxOf "+L(stop)+")).toArray",atReturn);
  }
  if(!failed){
    audit.observe("(path "+[named,fresh,structured,cap].join(" ")+").toArray",trace);
    const produced="setupRows "+fresh+" "+cap;
    const setupLog="("+seedTerm+"++"+produced+")";
    if(backend){
      audit.observe("state ("+setupLog+".foldl mode none)",prePinState.sandbox??"<unset>");
      audit.observe("state ("+setupLog+".foldl policy none)",prePinState.approval??"<unset>");
      audit.observe("(("+pinsTerm+").map (fun e => #[e.tag,e.mode,e.policy])).toArray",pinValues);
    }
    const base=backend?"("+setupLog+"++"+pinsTerm+")":setupLog;
    audit.observe("state ("+base+".foldl mode none)",mode.stateOf(childSession)??"<unset>");
    audit.observe("state ("+base+".foldl policy none)",approval.stateOf(childSession).policy??"<unset>");
    childSession.append=append;
    append("turn/start",{});
    const svc=Object.assign(new Approval(),{approvalProjectionHandle:approval,config:{policy:"ask"},
      ctx:{waterfall:async()=>"allowed-once"}});
    const fs=Object.assign(new File(),{policy,escalationModes:["workspace-write","danger-full-access"],ctx:{
      get:k=>k==="approval" && hasApproval?svc:undefined}});
    for(const target of [undefined,"workspace-write","danger-full-access"]){
      const why=target===undefined?undefined:"fixture reason";
      let sent;
      try{sent=await fs.resolvePolicy("edit",{sandbox_permissions:target,justification:why},
        {agent,callId:"slot",signal:AbortSignal.any([])});}
      catch(e){if(!(e instanceof Refusal))throw e;}
      const args="⟨"+opt(target)+","+opt(why)+",false⟩";
      const decision="⟨"+hasApproval+', "ask",false,false,false,"allowed-once",true⟩';
      const term="tool .file ⟨\"workspace-write\",\"/fixture\",none,some \"chosen\"⟩ ⟨some 1,\"edit\",\"slot\"⟩ "+
        args+" "+decision+" "+base+" [] "+base+" []";
      audit.observe("state (("+term+").output.map Escalation.Policy.mode)",sent?.mode??"<unset>");
    }
  }
  cases++;return atReturn;
}
async function familyTree(){
  for(const start of [undefined,"read-only","workspace-write","danger-full-access"]){
    const {mode}=await registry(true);
    const service=Object.assign(new Policy(),{sandboxModeProjectionHandle:mode});
    let parent=session("root");
    if(start)setSandboxMode(parent,start);
    const root=es(parent.snapshotEvents()), hops=[];
    for(let depth=0;depth<4;depth++){
      const child=session("child"+depth), name=depth%2?"auto":"read-only";
      setSandboxMode(child,depth%2?"danger-full-access":"workspace-write");
      const before=es(child.snapshotEvents());
      const ctx={get:k=>({permissionPresets:{current:()=>name},sandboxPolicy:service,approval:{}})[k]};
      const cap=delegated.captureDelegatedPolicyOverrides({ctx,session:parent});
      setSandboxMode(parent,"danger-full-access");
      delegated.appendDelegatedPolicyOverrides(child,cap);
      const tail=[{type:"tool/result",data:{mode:"read-only"}}];
      tail.forEach(e=>child.append(e.type,e.data));
      hops.push("⟨"+opt(name)+","+before+","+es(tail)+"⟩");
      audit.observe("state ((descendant "+root+" ["+hops.join(",")+"]).foldl mode none)",mode.stateOf(child));
      parent=child;
    }
  }
}


(async()=>{
  await familyTree();
  for(const fresh of [true,false])for(const named of [true,false])for(const structured of [true,false]){
    const opts={fresh,named,structured};
    const normal=await run(opts);
    for(const stop of normal)await run({...opts,stop});
  }
  for(const m of [null,"read-only","danger-full-access"])for(const hasApproval of [false,true])
    await run({parentMode:m,hasApproval});
  for(const backend of ["spawn","fork"])for(const earlyEnd of [false,true])for(const lateEnd of [false,true])
    for(const parentMode of [null,"read-only"])await run({backend,earlyEnd,lateEnd,parentMode});
  await run({abortSetup:"directory"});await run({named:true,abortSetup:"compose"});
  console.log("Recorded "+audit.write()+" child factory and permission observations from "+cases+" local startup schedules.");
})().catch(e=>{console.error(e);process.exitCode=1;});
