// Observe both the verdict and the order of reads at the two production
// preparation boundaries. Tool/error payload construction is local and total.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const [compiler,pi,dsh,out]=process.argv.slice(2);
const fixtures=require("./source-fixture.cjs");
const {file,load,declarations}=fixtures(compiler,pi);
const ds=fixtures(compiler,dsh);
const {ts,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const agent=file("agent/src/agent-loop.ts");
const program=agent.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
const preparePi=load(program,"prepareToolCall",{PI_ATTRIBUTION:"",validateToolArguments:(_t,c)=>c.arguments});
const pipe=ds.file("core/tools/src/pipeline.ts");
const Slot=ds.methods(pipe,["prepare"],{scopeTarget:()=>undefined,
  toolAbortedBeforeDispatchResult:()=>({}),toolErrorResult:()=>({})});
const runner=file("coding-agent/src/core/nested-tool-calls.ts");
const exclusive=decl(decl(runner,"execute"),"exclusive").initializer;
const queue=load("function queue(scope,name){return "+exclusive.getText()+"}","queue");
const ext=file("coding-agent/src/core/extensions/runner.ts");
const snapshotEventHandlers=load(declarations(ext,["snapshotEventHandlers"]),"snapshotEventHandlers");
const Dispatch=fixtures(compiler,pi).methods(ext,["emitToolCall"],{snapshotEventHandlers});
const lines=["import StockToolFields","open HarnessSecurity BranchSemantics PermissionBranchAST",
  "private def run (p : Source α) (yes : List String) (fault : Option String) := p.compile.eval",
  "  (fun k (trace : List String) => (trace ++ [k], if some k = fault then none else some (yes.contains k))) []"];
const q=JSON.stringify,list=xs=>"["+xs.map(q).join(",")+"]";
function sample(flags,fail){
  const trace=[];
  return {trace,read(k){trace.push(k);if(k===fail)throw Error("read failed");return flags[k];}};
}
function observe(name,flags,fail,trace,verdict,fallback){
  const call="(run "+name+" "+list(Object.keys(flags).filter(k=>flags[k]))+" "+(fail?'(some '+q(fail)+')':"none")+")";
  lines.push("#guard "+call+".1 == "+list(trace));
  if(fallback!==undefined)lines.push("#guard "+call+".2.getD "+q(fallback)+" == "+q(verdict));
  else lines.push("#guard "+call+".2 == "+(verdict===undefined?"none":"some "+q(verdict)));
}
async function dshCase(kind,caller,approval,guard,late,fail){
  const flags={callerAtAsk:caller,approvalCancelled:approval,cancel:kind==="cancel",allow:kind==="allow",guardDenied:guard,callerLate:late};
  const {trace,read}=sample(flags,fail);
  const slot=new Slot();
  slot.createExecution=exec=>({kind:"ready",exec});
  let signalReads=0,kindReads=0;
  slot.callerCancelled=()=>{switch(signalReads++){case 0:return false;case 1:return read("callerAtAsk");default:return read("callerLate");}};
  slot.ctx={waterfall:async()=>({kind:"ask"})};
  slot.serviceAsk=async()=>({decision:{get kind(){read(kindReads++===0?"cancel":"allow");return kind;},reason:"test"},
    get approvalCancelled(){return read("approvalCancelled");}});
  slot.tools={checkGuards:()=>read("guardDenied")?{reason:"test"}:undefined};
  slot.materializeFinalResult=x=>x;
  const actual=await slot.prepare({});
  observe("dshAfterResolution",flags,fail,trace,actual.kind,"final-result");
}
async function resolutionCase(gateKind,approvalKind){
  const flags={ask:gateKind==="ask"},{trace,read}=sample(flags);
  const slot=new Slot();
  let first=true,selected,called=0;
  const gate={get kind(){if(first){first=false;read("ask");}else selected="gate";return gateKind;}};
  const approved={get kind(){selected="approval";return approvalKind;}};
  slot.createExecution=exec=>({kind:"ready",exec});
  slot.callerCancelled=()=>false;
  slot.ctx={waterfall:async()=>gate};
  slot.serviceAsk=async(_exec,proposal)=>{assert.equal(proposal,gate);called++;return {decision:approved,approvalCancelled:false};};
  slot.tools={checkGuards:()=>undefined};
  slot.materializeFinalResult=x=>x;
  const result=await slot.prepare({});
  assert.ok(selected==="approval"||selected==="gate");
  assert.equal(called,Number(selected==="approval"));
  observe("chooseApproval",flags,undefined,trace,selected==="approval");
  lines.push("#guard (PermissionTranslation.effective "+q(gateKind)+" "+q(approvalKind)+' == "allow") == '+(result.kind==="dispatch"));
}
// Execute the pinned native method with an inert tool. Keep its post-entry
// signal check separate from the cancellation sample taken before resolution.
async function nativeCase(missingState, aborted, found, nested, fail) {
  const flags = {missingState, aborted, found};
  const {trace, read} = sample(flags, fail);
  const fusedSignal = {}, wrapperSignal = {}, callerSignal = {};
  const exec = {name:"probe", agent:{}, toolSet:{}, arguments:{}, signal:wrapperSignal};
  if (nested) exec.parent = {};
  const state = {callerSignal, bodyInvoked:false};
  let signalChecks = 0, fusionArgs, resolveArgs, bodyArgs, marked, bodySignal, failure;
  class MissingTool extends Error {}
  const Native = ds.methods(pipe, ["dispatchToolBody"], {
    fuseToolSignals(...args) {
      fusionArgs = args;
      return {signal:fusedSignal, dispose() {}};
    },
    isAborted(signal) {
      assert.equal(signal, fusedSignal);
      return signalChecks++ === 0 ? read("aborted") : false;
    },
    toolAbortedBeforeDispatchResult: () => "cancelled",
    ToolNotFoundError: MissingTool,
    toolErrorResult(error) { failure = error; },
  });
  const slot = new Native();
  let lookupExec;
  slot.cancellationStates = {get(key) {
    lookupExec = key;
    return read("missingState") ? undefined : state;
  }};
  slot.resolveExecution = (...args) => {
    resolveArgs = args;
    return read("found") ? {execute(...args) {
      bodyArgs = args;
      marked = state.bodyInvoked;
      bodySignal = exec.signal;
    }} : undefined;
  };
  slot.createSuccessResult = () => "done";
  let result;
  try { result = await slot.dispatchToolBody(exec); }
  catch (error) { failure = error; }
  const faultReached = fail !== undefined && trace.includes(fail);
  if (faultReached) assert.equal(failure?.message, "read failed");
  else if (missingState) assert.match(failure?.message, /missing cancellation state/);
  else if (aborted) assert.equal(result, "cancelled");
  else if (!found) assert.ok(failure instanceof MissingTool);
  else assert.equal(result, "done");
  assert.equal(lookupExec, exec);
  if (fusionArgs) {
    assert.equal(fusionArgs[0], callerSignal);
    assert.equal(fusionArgs[1], wrapperSignal);
  }
  if (resolveArgs) {
    assert.equal(resolveArgs[0], exec.name);
    assert.equal(resolveArgs[1], exec.agent);
    assert.equal(resolveArgs[2], nested);
    assert.equal(resolveArgs[3], exec.toolSet);
  }
  if (bodyArgs) {
    assert.equal(marked, true);
    assert.equal(bodySignal, fusedSignal);
    assert.equal(bodyArgs[0], exec.arguments);
    assert.equal(bodyArgs[1], exec);
  }
  assert.equal(state.bodyInvoked, Boolean(bodyArgs));
  assert.equal(exec.signal, wrapperSignal);
  observe("dshNativeEntry", flags, fail, trace, faultReached ? undefined : Boolean(bodyArgs));
}
async function piCase(aborted,blocked,fail){
  const flags={aborted,blocked},{trace,read}=sample(flags,fail);
  let atHook=false;
  const signal={get aborted(){return atHook?read("aborted"):false;}};
  const hooks={beforeToolCall:async()=>{atHook=true;return {get block(){return read("blocked");}};}};
  const actual=await preparePi({tools:[{name:"probe"}]},{},{name:"probe",arguments:{}},hooks,signal);
  observe("piAfterHook",flags,fail,trace,actual.kind,"immediate");
}
function queueCase(held,global,tool,fail){
  const flags={held,global,tool},{trace,read}=sample(flags,fail);
  const host={isSequential:()=>read("global"),getTools:()=>[{name:"probe",executionMode:read("tool")?"sequential":"parallel"}]};
  let result;
  try{result=queue.call({host},{get holdsQueue(){return read("held");}},"probe");}catch(e){assert.equal(e.message,"read failed");}
  observe("piQueue",flags,fail,trace,result);
}
async function handlerCase(truthy,blocked){
  const flags={truthy,blocked},{trace,read}=sample(flags);
  const value={get block(){return read("blocked");}};
  const handler=async()=>read("truthy")?value:undefined;
  const runner=new Dispatch();
  let reachedTail=false;
  runner.createContext=()=>({});
  runner.extensions=[{handlers:new Map([["tool_call",[handler,async()=>{reachedTail=true;}] ]])}];
  const result=await runner.emitToolCall({});
  assert.ok(result===undefined||result===value);
  observe("piHandler",flags,undefined,trace,!reachedTail?"stop":result===value?"replace":"keep");
}
async function main(){
  const bool=[false,true];
  for (const missing of bool) for (const aborted of bool) for (const found of bool)
    for (const nested of bool) for (const fail of [undefined,"missingState","aborted","found"])
      await nativeCase(missing,aborted,found,nested,fail);
  for(const gate of ["allow","ask","deny","cancel"])for(const a of ["allow","deny","cancel"])await resolutionCase(gate,a);
  for(const kind of ["allow","deny","cancel"])for(const caller of bool)for(const approval of bool)
    for(const guard of bool)for(const late of bool)await dshCase(kind,caller,approval,guard,late);
  for(const fail of ["callerAtAsk","approvalCancelled","cancel","allow","guardDenied","callerLate"])
    await dshCase("allow",true,false,false,false,fail);
  for(const a of bool)for(const b of bool){
    for(const fail of [undefined,"aborted","blocked"])await piCase(a,b,fail);
    await handlerCase(a,b);
    for(const c of bool)for(const fail of [undefined,"held","global","tool"])queueCase(a,b,c,fail);
  }
  await require("./scheduled-native-fixture.cjs")(compiler,dsh,lines);
  await require("./stock-tool-fields-compare.cjs")(compiler,dsh,lines);
  fs.writeFileSync(path.join(out,"PermissionBranchObservations.lean"),lines.join("\n")+"\n");
  console.log("Permission branch returns and ordered reads:",lines.filter(l=>l.startsWith("#guard")).length);
}
main().catch(e=>{console.error(e);process.exitCode=1;});
