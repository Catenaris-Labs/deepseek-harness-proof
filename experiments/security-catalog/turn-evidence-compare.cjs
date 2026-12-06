// Run turn() against the stock Session. The model-call result, error timing,
// pending input and injected append failures are controlled fixture inputs.
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
module.exports=async function compare({compiler,dsh,out,signout}) {
  const fixture=require("./session-format-fixture.cjs")(compiler,dsh);
  const source=require("./source-fixture.cjs")(compiler,dsh);
  const io=require("./posix-journal-fixture.cjs")(compiler,dsh,fixture,source);
  const {installCheckpoint}=require("./waterfall-fixture.cjs")(compiler,dsh,fixture.createToolResultMessage);
  const module=source.file("util/values/src/index.ts").statements.map(n=>n.getText())
    .filter(s=>!s.startsWith("import ")&&!s.startsWith("export {")).join("\n");
  const util=source.load(module,"({snapshotJsonValue,isJsonValue,deepFreeze,assertNever})");
  const open=require("./sdk-journal-fixture.cjs")({...source,...io,fixture,installCheckpoint,util,out,compiler,dsh});
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {load,file,declarations}=source;
  const agent=file("core/agent-loop/src/agent.ts"),policy=file("llm/llm-deepseek-account/src/account-tasks.ts");
  const method=name=>only(agent,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name).getText();
  const getter=only(agent,n=>ts.isGetAccessorDeclaration(n)&&n.name.getText()==="status").getText();
  const aborted=load(declarations(agent,["abortedCancelCause"]),"abortedCancelCause",{assertNever:assert.fail});
  const cancel=load(declarations(policy,["isRunningAccountTask","cancelAccountTasks"]),"cancelAccountTasks");
  class LlmError extends Error {}
  class ToolActivationError extends Error {}
  const Loop=load("class Loop {"+getter+"\n"+["cancel","turn","throwError"].map(method).join("\n")+"}","Loop",
    {abortedCancelCause:aborted,LlmError,ToolActivationError,ToolCallRecovery:fixture.ToolCallRecovery,errorChain:e=>e.message});
  const controller=file("api/session-controller/src/continuation.ts");
  const apply=only(controller,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="apply").initializer.getText();
  const definition=load(declarations(controller,["EMPTY","CONTINUABLE_FAILURES"])+"\nconst apply="+apply,"apply");
  const quote=JSON.stringify,json=v=>"(j "+quote(quote(v))+")";
  const lines=["import TurnEvidence","open HarnessSecurity TurnEvidence Lean",
    'private def j (s : String) := (Json.parse s).toOption.getD .null'];
  let runs=0,checks=0,files=0;
  const guard=(term,v)=>{lines.push("#guard ("+term+") == "+v);checks++;};
  const modes=["early","start-refused","start-post","during-read","parent-first","disposed","user","private-stack","step",
    "restore-refused","deferred-refused","end-refused","end-post","late","late-error","blocked","max","empty","error","file-logout","file-post-error"];
  async function exercise(mode,session,live) {
    const n=++runs, controller=new AbortController(),pending=new Map(), phase={kind:"running",turn:1,step:0,abort:controller,
      restoreOnAbort:["deferred-refused","restore-refused","step"].includes(mode),wakeRequested:false};
    const err=Object.assign(new LlmError("fixture"),{failure:{code:"TIMEOUT",message:"public fixture failure"}});
    const listen=new Set(),inbox={nextStep:[],nextTurn:[],hasPending:false,splice(){if(mode==="restore-refused")throw err;}};
    const loop=Object.assign(new Loop(),{session,phase,unadmitted:pending,inbox,ctx:{on:(_,fn)=>{listen.add(fn);return ()=>listen.delete(fn);}},
      dispatch:{emit(){},serial:async()=>{}}});
    const account="deepseek-account";
    session.append("turn/start",{turn:1});
    session.append("step/start",{turn:1,step:1});
    session.append("request/context",{provider:account,model:"fixture"});
    session.append("step/end",{turn:1,step:1});
    session.append("turn/end",{turn:1,reason:{kind:"completed"}});
    const startSeq=session.snapshotEvents().length;
    const cancelTasks=()=>cancel({get:()=>({list:()=>[loop]})},account);
    const native=()=>{if(mode==="parent-first")loop.cancel({kind:"parent"},{keepInbox:true});
      if(mode==="user"||mode==="disposed")loop.cancel({kind:mode},{keepInbox:true});
      cancelTasks();if(mode==="private-stack")controller.signal.reason.stack={private:"fixture-secret"};};
    const stepModes=["step","restore-refused","deferred-refused","max"];
    loop.preStep=async()=>{
      if(stepModes.includes(mode)) {
        pending.set("queued",{source:"next-step",message:{id:"queued"}});
        return {kind:"enter",messages:[1],toolSet:{dispose(){}}};
      }
      if(mode==="blocked")return {kind:"reject"};
      if(mode==="empty"||mode==="late")return {kind:"enter",messages:[],toolSet:{dispose(){}}};
      if(mode.startsWith("file-")) {
        const listeners=new Map(),registry={list:()=>[loop]};
        const ctx={get:()=>registry,inject:(names,fn)=>fn(ctx),on:(name,fn)=>listeners.set(name,fn),
          effect:fn=>fn(),deepseekAccount:{registerRunningTaskReport:()=>()=>{}},agents:registry};
        const install=load(declarations(policy,["isRunningAccountTask","cancelAccountTasks","installAccountTaskCancellation"]),
          "installAccountTaskCancellation",{LlmError});
        install(ctx,account);
        await signout(()=>listeners.get("deepseek-account/signed-out")(),mode==="file-post-error");
      } else if(!["error","late-error"].includes(mode))native();
      throw err;
    };
    loop.step=async()=>{if(mode==="max")return {kind:"max-tokens"};native();throw err;};
    const original=session.append.bind(session);
    let endSeq, endTime;
    session.append=(type,data,...opts)=>{
      if((mode==="start-refused"&&type==="turn/start")||(mode==="end-refused"&&type==="turn/end")||
        (mode==="deferred-refused"&&type==="step/end"))throw err;
      if(["late","late-error"].includes(mode)&&type==="turn/end")native();
      if(type==="turn/end")endSeq=session.snapshotEvents().length;
      const event=original(type,data,...opts);
      for(const fn of listen)fn(session,event);
      if(type==="turn/end")endTime=event.time;
      if((mode==="end-post"&&type==="turn/end")||(mode==="start-post"&&type==="turn/start"))throw err;
      return event;
    };
    let endClears=0, boundary=false;
    const clear=pending.clear.bind(pending);
    pending.clear=()=>{if(boundary)endClears++;clear();};
    const pre=loop.preStep;
    loop.preStep=async(...args)=>{boundary=true;return pre(...args);};
    if(mode==="early")native();
    try{await loop.turn();}catch(e){if(e!==err && e!==controller.signal.reason)throw e;}
    const rows=session.snapshotEvents(),terminal=rows.filter(e=>e.type==="turn/end"&&e.data.turn===2);
    const claim="p"+n, exit="x"+n;
    const start=mode==="start-refused"?".beforePush":mode==="start-post"?".afterPush":".returned";
    const finish=mode==="end-refused"?".beforePush":mode==="end-post"?".afterPush":".returned";
    const inStep=stepModes.includes(mode),interruptedStep=inStep&&mode!=="max";
    lines.push("private def "+claim+" := unwind "+[mode!=="early",start,inStep,interruptedStep,phase.restoreOnAbort,
      inStep?1:0,interruptedStep||["during-read","parent-first","user","disposed","private-stack","end-refused","end-post","file-logout"].includes(mode),
      phase.restoreOnAbort,inStep?1:0,mode!=="restore-refused",mode!=="deferred-refused",finish].join(" "));
    const reason=mode==="parent-first"?".parent":mode==="disposed"?".disposed":mode==="user"?".user":'(.hook AccountTasks.hook)';
    const x=mode==="blocked"?".blocked":mode==="max"?".maxTokens":["late","empty"].includes(mode)?".completed":
      ".caught "+(["error","late-error","file-post-error"].includes(mode)?"none":"(some "+reason+")")+" "+json(err.failure);
    lines.push("private def "+exit+" : Exit := "+x);
    guard("(recorded "+claim+" 2 "+(endSeq??0)+" "+json(endTime??0)+" "+exit+" ()).toArray",
      "#["+terminal.map(json).join(",")+"]");
    guard("clearedAtEnd "+claim,String(endClears===1));
    if(terminal.length){
      const e=terminal[0];
      for(const admitted of [false,true])for(const failedAttempt of [false,true]) {
        const next=definition({admitted,failedAttempt,ending:5},e);
        guard("continuation (ending "+exit+" ()) "+e.seq+" "+admitted+" "+failedAttempt,next.ending===null?"none":"some "+next.ending);
      }
    }
    if(live) {
      const stored=await live.flushRead();assert.deepEqual(stored,rows);
      if(terminal.length) {
        const start=stored[startSeq];
        assert.equal(start.type,"turn/start");assert.equal(start.data.turn,2);
        guard("Fork.row \"turn/start\" "+startSeq+" "+json(start.time)+' (Fork.obj [("turn",toJson (2 : Nat))])',json(start));
        guard("finalRow 2 "+endSeq+" "+json(endTime)+" (ending "+exit+" ())",json(stored[endSeq]));
      }
      const {before,first,second}=await live.resumeCopy();assert.deepEqual(before,stored);
      const hist="h"+n,restored="r"+n;
      lines.push("private def "+hist+" : List Json := ["+stored.map(json).join(",")+"]",
        "private def "+restored+" : List Json := ["+first.map(json).join(",")+"]");
      guard("ResumeStability.history "+hist+" "+json(first.at(-1).time),"some "+restored);
      assert.deepEqual(first,second);files++;
    }
  }
  for(const mode of modes){
    const header={id:"fixture",version:fixture.session.SESSION_FORMAT_VERSION,createdAt:0,cwd:"/fixture",isSeeded:false};
    await exercise(mode,fixture.Session.fromRestore(header.id,[],header,0,"detached"),null);
    if(["during-read","early","step","restore-refused","deferred-refused","end-refused","end-post","start-post","late","late-error","error","file-logout","file-post-error"].includes(mode)) {
      for(const format of ["none","zstd"]) {
        const live=await open(header,undefined,{},false,format,false);
        try{await exercise(mode,live.current,live);}finally{await live.close();}
      }
    }
  }
  fs.writeFileSync(path.join(out,"TurnEvidenceObservations.lean"),lines.join("\n")+"\n");
  console.log("Turn cancellation evidence:",runs,"turns,",files,"file reopen and double-resume histories,",checks,"Lean observations");
};
