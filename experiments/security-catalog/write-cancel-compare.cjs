// Stock dispatch, write tool, sandbox/local methods and atomic writer. Native
// POSIX staging and destination operations run in a fresh directory per case.
const fs=require("node:fs/promises"),path=require("node:path"),assert=require("node:assert/strict");
const {randomUUID}=require("node:crypto");
const {oracle,literal}=require("./oracle.cjs");
module.exports=async function compare({compiler,dsh,out,signout}) {
  const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
  const io=file("fs/fs-local/src/fsio.ts"),pipeline=file("core/tools/src/pipeline.ts");
  const factory=require("./fs-publication-fixture.cjs");
  const makeAtomic=factory({load,decl,fsio:io}),classes=factory.localWriter({load,decl,
    tree:file("fs/fs-local/src/index.ts"),backend:file("fs/fs-sandbox/src/index.ts")});
  const read=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
  const cls=(p,n,env={})=>load(only(file(p),x=>ts.isClassDeclaration(x)&&x.name?.text===n).getText(),n,env);
  const HarnessError=cls("util/error/src/index.ts","HarnessError");
  const FsError=cls("fs/fs/src/types.ts","FsError",{HarnessError});
  const helpers=read(io,["throwIfAborted","isENOENT","isENOTDIR","isEEXIST","isPermissionError","isAbortError",
    "errorMessage","writeIoError","throwGuardedCreateFailure","removeStagingDirOrThrow"],{FsError});
  const impl=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&!!n.body).getText();
  const writeTree=file("fs/tool-fs/src/write.ts"),sandboxTree=file("fs/tool-fs/src/sandbox.ts");
  const remediator=only(file("fs/tool-fs/src/error.ts"),n=>ts.isFunctionDeclaration(n)&&n.name?.text==="remediateFsError"&&!!n.body);
  const remediate=load(remediator.getText(),"remediateFsError",{FsError});
  const policyClass=require("./escalation-service-fixture.cjs")(compiler,dsh).File;
  const mapper=load("class Mapper {"+impl(sandboxTree,"mapError")+"}","Mapper",{
    FsError,sandboxDenialMarker:s=>s,escalationHintMarker:s=>s});
  const writeTool=load(declarations(writeTree,["parseWriteArgs"])+"\nfunction tool(ctx,sandbox){return {"+
    impl(writeTree,"execute")+"}}","tool",{remediateFsError:remediate,ToolArgsError:Error,
    sessionResolveOptions:read(file("fs/tool-fs/src/session-cwd.ts"),["sessionResolveOptions"]).sessionResolveOptions,
    mutationResult:()=>({content:[]})});
  const body=methods(pipeline,["dispatchToolBody"],{...read(pipeline,["fuseToolSignals","isAborted","isUnclassifiedCancellation",
    "toolAbortedBeforeDispatchResult","toolAbortedResult","toolErrorResult","toolErrorMessage","errorInfo"],{HarnessError,
    ...read(file("core/tools/src/contracts.ts"),["TOOL_ABORTED","TOOL_ABORTED_BEFORE_DISPATCH"])})});
  const policySource=file("llm/llm-deepseek-account/src/account-tasks.ts");
  const {cancelAccountTasks:cancel,installAccountTaskCancellation:install}=read(policySource,
    ["isRunningAccountTask","cancelAccountTasks","installAccountTaskCancellation"],{LlmError:Error});
  const agent=file("core/agent-loop/src/agent.ts");
  const {fixture,open}=require("./sdk-journal-fixture.cjs").testRuntime(compiler,dsh,out);
  const status=only(agent,n=>ts.isGetAccessorDeclaration(n)&&n.name.getText()==="status");
  const Loop=load("class Loop {"+status.getText()+"\n"+["cancel","turn","throwError"].map(x=>impl(agent,x)).join("\n")+"}","Loop",{
    ...read(agent,["abortedCancelCause"],{assertNever:assert.fail}),ToolCallRecovery:fixture.ToolCallRecovery,
    LlmError:Error,ToolActivationError:Error,errorChain:e=>e.message});
  const defs=["open WriteCancel FileWrite",
    'private def reasonFields (x : TurnEvidence.Exit) := let j := TurnEvidence.ending x (); let r := Fork.val j "reason"; #[#[Fork.txt j "kind",Fork.txt r "kind",Fork.txt r "reason"]]',
    'private def targ (key : String) : Target := ⟨key,key⟩',
    'private def host (key root : String) : Host := ⟨fun _ => some (targ key),id,some,"/tmp",fun k r => some (k == key && r == root)⟩',
    'private def policy (mode root : String) : Escalation.Policy := ⟨mode,root,none,none⟩',
    'private def io (s : FileWrite.State) (mode inspector : Bool) (refused : String) : IOView := ⟨fun _ => some s, fun _ => stagedOK mode inspector (fun op => op != refused),mode,"posix",false⟩',
    'private def opname (a : Attempt) := match a.operation with | .link => "link" | .rename => "rename" | .replace => "replace"'];
  const checks=oracle(out,"WriteCancelObservations","WriteCancel",defs);
  let n=0;
  async function run(intent,mode,source,root) {
    const dest=path.join(root,"out.txt"),text="written π\n",base="previous",rival="parallel creator";
    const value=x=>x===undefined?'(none : Option String)':"(some "+JSON.stringify(x)+")";
    const exists=intent==="replace",caller=new AbortController(),wrapper=new AbortController();
    const task=Object.assign(new Loop(),{session:{requestContext:()=>({provider:"deepseek-account"})},
      phase:{kind:"running",abort:caller,turn:0,step:0,restoreOnAbort:false},unadmitted:new Set(),inbox:new Set()});
    const abort=()=>source==="account"?cancel({get:()=>({list:()=>[task]})},"deepseek-account"):wrapper.abort("wrapper");
    const atLogout=mode.startsWith("logout-"),notify=mode==="logout-stage"||mode==="logout-cleanup";
    let notices=0;
    async function removeGrant() {
      const listeners=new Map(),agents={list:()=>[task]};
      const ctx={agents,get:()=>agents,deepseekAccount:{registerRunningTaskReport:()=>()=>{}},
        on:(key,fn)=>listeners.set(key,fn),inject:(_names,fn)=>fn(ctx),effect:fn=>fn()};
      install(ctx,"deepseek-account");
      await signout(()=>{notices++;listeners.get("deepseek-account/signed-out")();},!notify);
    }
    if(exists)await fs.writeFile(dest,base);
    const probes=[],calls=[],permissions=[];
    let bodyReturned=false;
    const primitive=async(name,from,to)=>{
      const bytes=await fs.readFile(from,"utf8");calls.push([name,to,bytes]);
      if(mode==="rival")await fs.writeFile(dest,rival,{flag:"wx"});
      if(mode==="syscall-failure")throw Object.assign(new Error("fixture publication"),{code:"EIO"});
      const issued=fs[name](from,to);
      if(mode==="issued")abort();
      return issued;
    };
    const stages=[];
    let stagingFailed=false,chmodCalls=0;
    const failAt={"write-failure":"handle.writeFile","sync-failure":"handle.sync","close-failure":"handle.close",
      "stage-failure":"internals.inspectTemp"}[mode]??"";
    async function stage(name,operation) {
      if(stagingFailed)return operation(); // catch cleanup may retry close
      if(name===failAt){stagingFailed=true;throw new FsError("fixture staging","FS_IO_ERROR");}
      const result=await operation();stages.push(name);return result;
    }
    const atomic=makeAtomic({...fs,...path,randomUUID,...helpers,
      mkdir:async(p,opts)=>{
        if(!opts.recursive)return stage("mkdir",()=>fs.mkdir(p,opts));
        const r=await fs.mkdir(p,opts);if(mode==="parent")abort();return r;
      },
      chmod:(...args)=>stage("chmod",()=>fs.chmod(...args)),
      open:async(...args)=>{
        const handle=await stage("open",()=>fs.open(...args));
        return {chmod:m=>stage(chmodCalls++?"handle.chmod(mode)":"handle.chmod(0o600)",()=>handle.chmod(m)),
          writeFile:(...params)=>stage("handle.writeFile",()=>handle.writeFile(...params)),
          sync:()=>stage("handle.sync",()=>handle.sync()),close:()=>stage("handle.close",()=>handle.close())};
      },
      link:(a,b)=>primitive("link",a,b),rename:(a,b)=>primitive("rename",a,b)});
    const probe=async p=>{
      if(probes.length&&["post-probe","late-probe-error"].includes(mode))throw new FsError("fixture post-publication probe","FS_IO_ERROR");
      let stat;try{stat=await fs.stat(p);}catch(e){if(e.code!=="ENOENT")throw e;}
      probes.push(p);return stat?{mode:stat.mode,type:"file",version:"v"}:null;
    };
    const Sandbox=classes({probe,FsError,writeFileAtomic:atomic,readTextForDiff:async()=>null,
      normalizeLineEndings:s=>s,writableRoots:()=>[root],isPathUnder:async(k,r)=>path.dirname(k)===r});
    const disk=new Sandbox();disk.config={diffBasisMaxBytes:0};disk.versionAfterWrite=()=>"next";disk.withLock=async(k,fn)=>fn();
    disk.resolve=async()=>({displayPath:dest,targetKey:dest});
    disk.internals={inspectTemp:({stagingDir,tempPath})=>stage("internals.inspectTemp",async()=>{
      assert.equal(await fs.readFile(tempPath,"utf8"),text);
      permissions.push([(await fs.stat(stagingDir)).mode&511,(await fs.stat(tempPath)).mode&511]);
      if(mode==="staging")abort();
      if(atLogout&&mode.endsWith("stage"))await removeGrant();
    }),removeStagingDir:async p=>{
      if(["cleanup-abort","late-probe-error"].includes(mode))abort();
      if(mode==="cleanup-failure")throw Error("fixture cleanup");
      if(atLogout&&mode.endsWith("cleanup"))await removeGrant();
      await fs.rm(p,{recursive:true,force:true});
    }};
    if(mode==="no-inspector")delete disk.internals.inspectTemp;
    const guard=intent==="create"?{kind:"createIfAbsent"}:exists?{kind:"replaceIfVersion",version:"v"}:undefined;
    const sandbox=new policyClass();sandbox.escalationModes=["workspace-write","danger-full-access"];
    sandbox.policy={resolve:()=>{if(mode==="body-entry")abort();return {mode:mode==="denied"?"read-only":"workspace-write"};}};
    sandbox.mapError=mapper.prototype.mapError;
    const ctx={fs:disk,workingDirectory:{ensure:async()=>root},waterfall:async()=>guard};
    const tool=writeTool(ctx,sandbox),slot=new body(),exec={name:"write",agent:task,callId:"write",arguments:{file_path:"out.txt",content:text},signal:wrapper.signal};
    const state={callerSignal:caller.signal,bodyInvoked:false};slot.cancellationStates=new WeakMap([[exec,state]]);
    slot.resolveExecution=()=>tool;slot.createSuccessResult=()=>{bodyReturned=true;return {content:[]};};
    if(mode==="before")abort();
    let res,turnReasons;
    if(atLogout) {
      const header={id:"write-proof",version:fixture.session.SESSION_FORMAT_VERSION,createdAt:0,cwd:"/fixture",isSeeded:false};
      const codec=intent==="replace"?"zstd":"none";
      const live=await open(header,undefined,{},false,codec,false);
      try {
        task.session=live.current;
        task.ctx={on:()=>()=>{}};
        task.inbox={nextStep:[],hasPending:false};task.dispatch={emit(){},serial:async()=>{}};
        task.preStep=async()=>({kind:"enter",messages:[1],toolSet:{dispose(){}}});
        task.step=async()=>{
          task.session.append("request/context",{provider:"deepseek-account",model:"fixture"});
          state.callerSignal=task.phase.abort.signal;
          res=await slot.dispatchToolBody(exec);
          return {kind:"completed"};
        };
        try{await task.turn();}catch(e){if(e!==caller.signal.reason)throw e;}
        const rows=await live.flushRead();assert.deepEqual(rows,task.session.snapshotEvents());
        const ends=rows.filter(e=>e.type==="turn/end");
        assert.equal(ends.length,1);assert.equal(ends[0].data.turn,1);
        turnReasons=ends.map(e=>[e.data.reason.kind,e.data.reason.reason?.kind??"",e.data.reason.reason?.reason??""]);
        const {before,first,second}=await live.resumeCopy();
        assert.deepEqual(before,rows);assert.deepEqual(first.slice(0,rows.length),rows);assert.deepEqual(second,first);
      }finally{await live.close();}
    }else res=await slot.dispatchToolBody(exec);
    const observed=await fs.readFile(dest,"utf8").catch(e=>{if(e.code!=="ENOENT")throw e;});
    const stamp="time"+n,ops="ops"+n++,msg=source==="account"?"deepseek-account/signed-out":"wrapper";
    const at=s=>mode===s?"["+literal(msg)+"]":"[]";
    defs.push("private def "+stamp+" : Timing := ⟨"+value(mode==="before"&&source==="account"?msg:undefined)+",.replaced "+
      value(mode==="before"&&source==="wrapper"?msg:undefined)+","+at("body-entry")+","+at("parent")+","+(mode==="logout-stage"?"["+literal(msg)+"]":at("staging"))+","+
      (["issued","cleanup-abort","late-probe-error","logout-cleanup"].includes(mode)?"["+literal(msg)+"]":"[]")+"⟩");
    const family=intent==="replace"?'(.replace "v")':"."+intent;
    defs.push("private def "+ops+" := attempts "+stamp+" (host "+literal(dest)+" "+literal(root)+") (some (policy "+
      literal(mode==="denied"?"read-only":"workspace-write")+" "+literal(root)+")) (targ "+literal(dest)+") "+family+" (io "+
      (exists?'(.file "v")':".missing")+" "+exists+" "+(mode!=="no-inspector")+" "+literal(failAt)+") "+JSON.stringify(text));
    const begins=!["before","body-entry","parent","denied"].includes(mode);
    const plan="Pure.writeStagingOps "+exists+" "+(mode!=="no-inspector");
    checks.observe("((if "+begins+" then ("+plan+").toList.takeWhile (fun op => op != "+literal(failAt)+") else []).toArray)",stages);
    // Serialize staged content as lines; the string literal encoder accepts only single-line values.
    checks.observe("("+ops+".map (fun a => #[opname a,a.path] ++ (a.content.splitOn \"\\n\").toArray)).toArray",
      calls.map(([op,p,s])=>[op,p,...s.split("\n")]));
    const old=mode==="rival"?rival:exists?base:undefined;
    checks.observe("(outcome "+ops+" "+value(old)+" "+(mode!=="syscall-failure")+
      ').toList.flatMap (fun s => s.splitOn "\\n") |>.toArray',observed===undefined?[]:observed.split("\n"));
    if(bodyReturned || mode==="before")checks.observe("(normalCode "+stamp+').getD ""',res.error?.info?.code??"ok");
    let failure;
    if(["body-entry","parent","staging","logout-stage"].includes(mode))failure="FS_ABORTED";
    if(["write-failure","sync-failure","close-failure","stage-failure","syscall-failure","post-probe","late-probe-error"].includes(mode))failure="FS_IO_ERROR";
    if(mode==="rival")failure="FS_NOT_OBSERVED";
    if(mode==="denied")failure="FS_SANDBOX_DENIED";
    checks.observe("(dispatchCode "+stamp+" "+value(failure)+').getD ""',res.error?.info?.code??"ok");
    if(mode==="rival")assert.ok(res.error.message.includes("has not been read"));
    const leftovers=(await fs.readdir(root)).filter(f=>f.endsWith(".tmpdir"));
    assert.equal(leftovers.length,Number(mode==="cleanup-failure"));
    assert.equal(state.bodyInvoked,mode!=="before");
    if(["body-entry","parent","staging","logout-stage"].includes(mode))assert.equal(res.error.info.code,"FS_ABORTED");
    if(["syscall-failure","stage-failure","post-probe"].includes(mode))assert.equal(res.error.info.code,"FS_IO_ERROR");
    if(mode==="rival")assert.equal(res.error.info.code,"FS_NOT_OBSERVED");
    assert.ok(permissions.every(([dir,temp])=>dir===0o700&&temp===0o600));
    if(turnReasons)checks.observe("reasonFields "+(notify?'(.caught (some (.hook AccountTasks.hook)) Lean.Json.null)':".completed"),turnReasons);
    assert.equal(notices,Number(notify));
    assert.equal(exec.signal,wrapper.signal);
  }
  for(const intent of ["create","replace","unconditional"])for(const mode of
    ["before","body-entry","parent","staging","issued","cleanup-abort","cleanup-failure","stage-failure","syscall-failure","post-probe","late-probe-error","denied","normal","no-inspector","write-failure","sync-failure","close-failure","logout-stage","logout-cleanup","logout-no-notice-stage","logout-no-notice-cleanup",...(intent==="create"?["rival"]:[])]) {
    for(const source of (["before","body-entry","parent","staging","issued","cleanup-abort","late-probe-error"].includes(mode)?["account","wrapper"]:["account"])) {
      const root=await fs.mkdtemp(path.join(out,"write-"));
      try{await run(intent,mode,source,root);}finally{await fs.rm(root,{recursive:true,force:true});}
    }
  }
  console.log("Local write cancellation:",n,"POSIX runs,",checks.write(),"observations");
};
