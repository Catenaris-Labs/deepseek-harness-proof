// Run stock tool methods with a recording shell service, then replay captured
// requests through the stock executor and sandbox with a recording subprocess.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,methods,declarations,load} = require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle} = require("./oracle.cjs");
const defs=["open Escalation"];
const launch=require("./shell-launch-compare.cjs")(compiler,dsh,out);
const check=oracle(out,"EscalationObservations","Escalation",defs);
const {Approval,File,Refusal,approveEscalation,validateEscalationArgs}=require("./escalation-service-fixture.cjs")(compiler,dsh);
const policy=file("sandbox/sandbox-policy/src/index.ts");
const Policy=methods(policy,["resolve","overrideOf","sessionWorkspaceRoot"],{
  isExecutionWorldPath:require("node:path").isAbsolute,
});
const caches=require("./policy-cache-fixture.cjs")(compiler,dsh);
function shellProbe(tool,label){
  const tree=file("shell/tool-"+tool+"/src/index.ts");
  const execute=only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="execute"&&n.body.getText().includes("const approvedMode"));
  const wrapper="approve"+label+"Escalation";
  const run=load(declarations(tree,["validate"+label+"Args","rejectUnadvertisedArgs","resolveWorkdir"])+
    "\nasync function probe(ctx,sandboxPolicy,args,exec,jobs,promote){const escalationModes=['workspace-write','danger-full-access'],backgroundEnabled=true;"+
    "const resolveSandboxPolicy="+decl(tree,"resolveSandboxPolicy").initializer.getText()+"; const "+wrapper+"="+decl(tree,wrapper).initializer.getText()+";\n"+
    "const startJob="+decl(tree,"startJob").initializer.getText()+"; return ({"+execute.getText()+"}).execute(args,exec);}", "probe",
    {approveEscalation,validateEscalationArgs,ToolArgsError:Refusal,launchFailure:e=>e,toolAborted:()=>new Refusal("cancelled"),
      ["canonical"+label+"Result"]:()=>({}),processSources:()=>({}),processOutcome:()=>({}),
      waitOnJob:async()=>({}),processJob:start=>({done:start(new AbortController().signal),cancel(){}})});
  return async (ctx,policy,args,exec,route)=>{
    let captured;
    const queued=[];
    const token={};
    ctx.shell={
      resolve(request){return {...request, fixtureToken:token};},
      async execute(spec){
        assert.equal(spec.fixtureToken,token);
        assert.equal(captured,undefined);
        captured=spec;
        return {result:async()=>({aborted:false})};
      }
    };
    ctx.logger={warn(){}};
    const jobs=route==="direct"?undefined:{start(task){
      if(route==="fallback")throw new Refusal("fixture registry refused admission");
      queued.push(task.run().done);return "fixture-job";
    }};
    await run(ctx,policy,{...args,run_in_background:route==="background"},exec,jobs,true);
    await Promise.all(queued);
    assert.ok(captured);
    assert.equal(captured.onExpiry,route==="background"||route==="promote"?"none":undefined);
    return captured;
  };
}
const shell={bash:shellProbe("bash","Bash"),pwsh:shellProbe("pwsh","Pwsh")};
const ptc=file("core/tool-executor-ptc/src/ptc.ts");
const runBody=only(ptc,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="run"&&
  n.initializer?.getText().includes("const approvedMode")).initializer.body.statements;
const cwdIndex=runBody.findIndex(st=>ts.isVariableStatement(st)&&st.declarationList.declarations[0].name.getText()==="cwd");
assert.ok(cwdIndex>0);
const program=load(declarations(ptc,["resolveSandboxPolicy"])+
  "\nasync function probe(ctx,exec,args,runtime,toolName,callSignal){"+runBody.slice(0,cwdIndex).map(st=>st.getText()).join("\n")+
  "\nreturn policy;}","probe",{approveEscalation,validateEscalationArgs,ToolArgsError:Refusal});
const managerSrc=file("boot/plugin-manager/src/tools.ts");
const managerBody=only(managerSrc,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="execute"&&n.body.getText().includes("approveEscalation")).body.statements;
const managerIndex=managerBody.findIndex(st=>ts.isVariableStatement(st)&&st.declarationList.declarations[0].name.getText()==="manager");
assert.ok(managerIndex>0);
const manage=load("async function probe(ctx,exec,args){"+managerBody.slice(0,managerIndex).map(st=>st.getText()).join("\n")+
  "\nreturn policy;}","probe",{approveEscalation});
const modes=["read-only","workspace-write","danger-full-access"];
const opt=s=>s===undefined?"none":"(some "+literal(s)+")";
let count=0;
async function run(f,src={}){
  const {mode="read-only",target="workspace-write",why="fixture reason",reply="allowed-once",
    service=true,agent=true,turn=true,fail="",early=false,race=false,throws=false,
    historyMode,historyPolicy}=src;
  const desired=target===null?undefined:target, justification=why===null?undefined:why;
  const history=[
    {type:"tool/result",data:{mode:"danger-full-access",policy:"ask"}},
    ...(historyMode?[{type:"sandbox/mode",data:{mode:historyMode}}]:[]),
    ...(historyPolicy?[{type:"approval/policy",data:{policy:historyPolicy}}]:[]),
    {type:"assistant/message",data:{mode:"danger-full-access",policy:"ask"}},
  ];
  const rows=[], questions=[];
  const {reg,mode:modeHandle,approval:approvalHandle}=await caches.registry();
  const session=caches.session("chosen",turn?[{type:"turn/start",data:{}},...history]:history);
  session.append=(tag,data)=>{
    if(tag===fail)throw new Refusal("fixture failed write");
    rows.push([tag,data]);
    reg.drive(session,caches.append(session,{type:tag,data}));
  };
  const ctx={}, policyService=new Policy(), svc=new Approval(), abort=new AbortController();
  const caller={session}, toolName=f==="file"?"edit":f==="manager"?"plugin_manager":f==="ptc"?"run_code":f;
  const exec={agent:agent?caller:undefined,signal:abort.signal,callId:"slot"};
  if(early)abort.abort();
  policyService.defaultMode=mode; policyService.workspaceRoot="/fixture"; policyService.additionalWritableRoots=["/shared"];
  policyService.writableRootRegistrations=new WeakMap();policyService.ctx={get:()=>undefined};
  policyService.sandboxModeProjectionHandle=modeHandle;
  svc.config={policy:"ask"};svc.approvalProjectionHandle=approvalHandle;
  svc.ctx={waterfall:async()=>{if(race)abort.abort();if(throws)throw new Error("fixture answer failed");return reply;}};
  ctx.sandboxPolicy=policyService;
  ctx.get=k=>{if(k==="sandboxPolicy")return policyService;assert.equal(k,"approval");return service?{request(q){
    assert.equal(q.agent,caller);assert.equal(q.signal,exec.signal);
    questions.push(q);return svc.request(q);
  }}:undefined;};
  ctx.workingDirectory={ensure:async()=>"/fixture"};
  ctx.shellEnv={collect:()=>({})};
  const args={command:"fixture",description:"fixture",sandbox_permissions:desired,justification};
  let result,request;
  const managementArgs={action:"list_version_exemptions"};
  try{
    if(f==="file"){
      const fs=new File();fs.ctx=ctx;fs.policy=policyService;fs.escalationModes=modes.slice(1);
      result=await fs.resolvePolicy(toolName,args,exec);
    } else if(f==="ptc")result=await program(ctx,exec,args,{sandboxMode:mode},toolName,exec.signal);
    else if(f==="manager")result=await manage(ctx,exec,managementArgs);
    else { request=await shell[f](ctx,policyService,args,exec,src.route??"direct"); result=request.sandboxPolicy; }
  }catch(err){if(err!==abort.signal.reason&&!(err instanceof Refusal)&&!String(err).includes("outside an open turn"))throw err;}
  const resultName="sample"+count++;
  const policyTerm='⟨'+literal(mode)+',"/fixture",some ["/shared"],'+opt(agent?"chosen":undefined)+'⟩';
  const call='⟨'+(agent?"some 7":"none")+','+literal(toolName)+',"slot"⟩';
  const arg="⟨"+opt(desired)+","+opt(justification)+","+(justification?.trim()==="")+"⟩";
  const decision='⟨'+[service,'"ask"',early,race,throws,literal(reply),turn&&fail===""].join(",")+'⟩';
  const es="["+history.map(e=>"⟨"+[e.type,e.data.mode??"",e.data.policy??""].map(literal).join(",")+"⟩").join(",")+"]";
  if(f==="bash" || f==="pwsh") await launch.bound(f,request,[policyTerm,call,arg,decision,es].join(" "));
  if(f==="manager"){
    const standing=agent?historyMode??mode:mode;
    const base=policyTerm.replace(literal(mode),literal(standing));
    const d=decision.replace('"ask"',literal(agent?historyPolicy??"ask":"ask"));
    defs.push("private def "+resultName+" := manager "+base+" "+call+" "+d+" "+literal(JSON.stringify(managementArgs))+" "+abort.signal.aborted);
  }else defs.push("private def "+resultName+" := fromHistory ."+f+" "+policyTerm+" "+call+" "+arg+" "+decision+" "+es);
  if(f==="manager"){
    // The adapter reaches the manager after a successful gate and one last
    // cancellation check. No replacement policy is passed to the manager.
    check.observe(resultName+".entered",result!==undefined);
  }
  const actual=result?'(some (⟨'+literal(result.mode)+','+literal(result.workspaceRoot)+',some ['+
    result.additionalWritableRoots.map(literal).join(",")+'],'+opt(result.sessionId)+'⟩ : Escalation.Policy))':'none';
  if(f!=="manager")check.observe(resultName+".output == "+actual,true);
  assert.ok(questions.length<=1);
  const ask=questions[0];
  const q=ask?'(some (⟨⟨some 7,'+literal(ask.toolName)+','+literal(ask.callId)+'⟩,'+
    literal(f==="manager"?"danger-full-access":desired)+','+literal(ask.reason)+'⟩ : Escalation.Ask))':'none';
  check.observe(resultName+".asked == "+q,true);
  if(result&&result.mode!==(agent?historyMode??mode:mode)){
    assert.equal(rows.length,2);
    assert.deepEqual(rows.map(([k])=>k),["approval/asked","approval/decided"]);
    assert.equal(rows[0][1].id,rows[1][1].id);
    assert.equal(rows[1][1].outcome,"allowed-once");
  }
}
(async()=>{
  for(const f of ["bash","pwsh","file","ptc"]){
    for(const mode of modes)for(const target of [...modes,null])await run(f,{mode,target});
    if(f==="bash"||f==="pwsh")for(const route of ["promote","background","fallback"])
      await run(f,{route,mode:"read-only",target:"workspace-write"});
    for(const opts of [{reply:"rejected"},{reply:"unavailable"},{reply:"cancelled"},{reply:"unexpected"},
      {early:true},{race:true},{throws:true},{service:false},{agent:false},{turn:false},
      {fail:"approval/asked"},{fail:"approval/decided"},{historyMode:"workspace-write"},
      {historyMode:"danger-full-access"},{historyPolicy:"never"},{target:null,why:null},{why:null},
      {target:"read-only",why:null},{target:"read-only",why:" "},{target:null,why:" "},
      {why:""},{target:"workspace-write",why:" 原因 "},{mode:"danger-full-access",historyMode:"read-only"}])await run(f,opts);
  }
  for(const opts of [{},{mode:"danger-full-access"},{mode:"danger-full-access",early:true},{agent:false},
    {service:false},{reply:"rejected"},{historyPolicy:"never"},{early:true},{race:true},{fail:"approval/decided"},
    {historyMode:"danger-full-access",historyPolicy:"never"}]) await run("manager",opts);
  await launch.finish();
  console.log("Recorded "+check.write()+" escalation and policy observations from "+count+" offline calls.");
})().catch(e=>{console.error(e);process.exitCode=1;});
