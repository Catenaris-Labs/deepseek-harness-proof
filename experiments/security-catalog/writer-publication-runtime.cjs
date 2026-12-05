// Stock lifecycle methods; the fixture supplies the Cordis owner and the
// machine construction/maintenance scheduler. The SDK fixture later runs
// the actual step implementation on the very machine the factory returns.
module.exports=function runtime(compiler,root,fixture){
  const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,root);
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const api=file("core/agent-loop/src/index.ts");
  const cls=only(api,n=>ts.isClassDeclaration(n)&&n.name?.text==="AgentLoop");
  const names=["raceAbort","raceAbortCall","assertAgentOptions","throwCollectedFailures"];
  const helpers=load(declarations(api,names),"({"+names.join(",")+"})");
  class Driver {
    constructor(ctx,id,options,session){this.id=id;this.ctx=ctx;this.session=session;this.scope={rawDispose(){},async dispose(){}};}
    runMaintenance(task){return task();}
    cancel(){}
    async whenIdle(){}
  }
  const Loop=methods(cls,["create","createAgent","resume","resumeWith","initializeAgent","createStoredSession","appendUnstoredSuffix"],{
    ...helpers,...fixture.session,SessionPreparation:fixture.SessionPreparation,
    interruptedTurnClosers:fixture.interruptedTurnClosers,ReactLoopAgent:Driver,INACTIVE_STATES:new Set()
  });
  return (ctx,track=()=>()=>{})=>Object.assign(new Loop(),{ctx,runtime:{ctx},
    ownership:{signal:new AbortController().signal,isActive:()=>true,track,trackWrapper(){}},
    modelProjectionHandle:{readerFor:()=>({})},inboxProjectionHandle:{readerFor:()=>({})}});
};
