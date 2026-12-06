// The batch scheduler, event bus, and two bundled wrappers are transpiled
// from the verified DSH tree. The host supplies in-memory sessions and timing.
module.exports=function fixtures(compiler,dsh,createToolResultMessage=input=>input) {
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {only,ts}=require("../lemmascript-catalog/source.cjs")(compiler);
  const filter=Symbol("Context.filter");
  const Events=methods(file("../vendor/cordis/src/events.ts"),["_resolve","waterfall","emit"],{Context:{filter}});
  const batch=file("core/tools/src/batch.ts");
  const settlement=only(batch,n=>ts.isClassDeclaration(n)&&n.name?.text==="BatchSettlement");
  const execute=load(settlement.getText()+"\n"+declarations(batch,["parseArguments","runGroup","executeToolBatch"]),
    "executeToolBatch",{createToolResultMessage,ToolBatchExecutionError:Error,TOOL_ABORTED_BEFORE_DISPATCH:"ABORTED_BEFORE_DISPATCH",assertNever:x=>{throw Error(String(x));}});
  const checkpoint=file("session/session-checkpoint-policy/src/index.ts");
  const installCheckpoint=load(declarations(checkpoint,["apply","abortedBeforeDispatchResult","afterCheckpoint"]),"apply",
    {TOOL_ABORTED_BEFORE_DISPATCH:"ABORTED_BEFORE_DISPATCH"});
  const timeout=file("guard/timeout-policy/src/index.ts");
  const timeoutPolicy=deadline=>load(declarations(timeout,["apply","toolTimeoutResult","TOOL_TIMEOUT"]),"apply",
    {deadline,timeoutOf:()=>undefined});
  const installTimeout=timeoutPolicy(signal=>({signal,[Symbol.dispose]() {}}));
  const failedDeadline=timeoutPolicy(()=>{throw Error("fixture deadline");});
  const terminal=file("terminal/terminal-bash/src/index.ts");
  const installFence=load(declarations(terminal,["ensureSandboxModeFence"]),"ensureSandboxModeFence",{sandboxModeFences:new WeakMap()});
  function bus() {
    const events=new Events();events._hooks=Object.create(null);
    events.on=(name,callback,options={})=>{
      const hooks=events._hooks[name]??=[];
      events._hooks[name]=hooks;hooks.push({global:options.global??false,ctx:options.ctx,callback});
    };
    return events;
  }
  return {filter,execute,installCheckpoint,installTimeout,timeoutPolicy,failedDeadline,installFence,bus};
};
