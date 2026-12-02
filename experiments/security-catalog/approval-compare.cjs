// The actual approval service, preparation and dispatch run in one call.
// Fixtures supply policy/UI decisions and a tool whose only effect is a count.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle} = require("./oracle.cjs");
const log = oracle(out,"ApprovalObservations","Approval");
const serviceSource=file("interaction/user-approval/src/index.ts");
const pipeline=file("core/tools/src/pipeline.ts");
const Service=methods(serviceSource,["request","decide"],{
  brandString:x=>x,randomUUID:()=>"fixture-request",scopeTarget:()=>undefined,
  OUTCOMES:load(declarations(serviceSource,["OUTCOMES"]),"OUTCOMES")
});
const helpers=["approvalDenial","isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult"];
const Slot=methods(pipeline,["prepare","serviceAsk","callerCancelled","dispatch","dispatchToolBody"],{
  ...load(declarations(pipeline,helpers),"({"+helpers.join(",")+"})",{
    APPROVAL_ERROR_NAME:"ApprovalError",TOOL_ABORTED_BEFORE_DISPATCH:"aborted",
    toolErrorResult:error=>({content:[],isError:true,error})
  }),
  scopeTarget:()=>undefined,APPROVAL_REJECTED:"rejected",APPROVAL_CANCELLED:"cancelled",APPROVAL_UNAVAILABLE:"unavailable",
  ToolNotFoundError:class extends Error{},toolErrorResult:error=>({content:[],isError:true,error})
});
let calls=0;
async function compare(settings) {
  const {gate="ask",policy="ask",reply="allowed-once",timing="normal",service=true,agent=true,
    guard=false,ready=true,delegate=true,found=true,prepareThrows=false}=settings;
  const controller=new AbortController(), signal=controller.signal;
  const events=[],session={append:(tag,data)=>events.push({tag,data})};
  const approval=new Service();
  approval.approvalStateOf=()=>({turnOpen:true});
  approval.effectivePolicy=()=>policy;
  approval.ctx={waterfall:async()=>{
    if(timing === "race") controller.abort();
    if(reply === "throws") throw Error("fixture answer");
    return reply;
  }};
  const exec={name:"fixture",callId:"slot",arguments:{slot:0},signal,agent:agent ? {session} : undefined};
  const slot=new Slot();
  slot.cancellationStates=new WeakMap([[exec,{callerSignal:signal,bodyInvoked:false}]]);
  slot.deferredContexts=new WeakMap([[exec,[]]]);
  slot.createExecution=()=>({kind:ready ? "ready" : "final-result",exec});
  slot.tools={checkGuards:()=>guard ? {reason:"guard"} : undefined};
  let entries=0;
  slot.resolveExecution=()=>found ? {execute:async()=>{entries++;return {content:[]};}} : undefined;
  slot.createSuccessResult=(_e,_t,v)=>v;
  slot.normalizeDispatchResult=(_e,v)=>v;
  slot.materializeFinalResult=v=>v;
  slot.ctx={get:()=>service ? approval : undefined,waterfall:async(_,event,_exec,next)=>{
    if(event === "tools/execute") return delegate ? next() : {content:[]};
    assert.equal(event,"tools/pre-execute");
    if(prepareThrows) throw Error("fixture preparation");
    if(timing === "beforeQuestion") controller.abort();
    return {kind:gate};
  }};
  if(timing === "onEntry") controller.abort();
  const prepared=await slot.prepare(exec);
  if(timing === "atBody") controller.abort();
  if(prepared.kind === "dispatch") await slot.dispatch(prepared.exec);
  assert.ok(entries <= 1);
  const sawQuestion=ready && timing !== "onEntry" && !prepareThrows && gate === "ask" && service && agent;
  assert.deepEqual(events.map(e=>e.tag),sawQuestion ? ["approval/asked","approval/decided"] : []);
  if(sawQuestion) {
    const [asked,decided]=events.map(e=>e.data);
    assert.equal(asked.toolName,exec.name);
    assert.equal(asked.callId,exec.callId);
    log.observe("dshAskPair "+literal(asked.id),[asked.id,decided.id]);
    log.observe("HarnessSecurity.Approval.answer "+[literal(policy),literal(reply),timing === "beforeQuestion",
      timing === "race",reply === "throws"].join(" "),decided.outcome);
  }
  const early=timing === "beforeQuestion";
  const race=timing === "race" && sawQuestion && policy !== "never";
  const cancelledAsk=sawQuestion && (early || race);
  const q="(⟨"+[service,agent,literal(policy),early,race,reply === "throws",literal(reply)].join(",")+
    "⟩ : HarnessSecurity.Approval.Question)";
  const stages="(⟨"+[ready,timing === "onEntry",guard,cancelledAsk,early || race,prepareThrows,
    delegate,early || race || timing === "atBody",found].join(",")+"⟩ : HarnessSecurity.Approval.Stages)";
  log.observe("HarnessSecurity.Approval.admitsBody "+literal(gate)+" "+q+" "+stages,entries === 1);
  calls++;
}
(async()=>{
  for(const policy of ["ask","never"]) for(const reply of ["allowed-once","rejected","cancelled","unavailable","other","throws"])
    for(const timing of ["normal","onEntry","beforeQuestion","race","atBody"]) await compare({policy,reply,timing});
  for(const gate of ["allow","deny","ask","cancel"])
    for(const settings of [{},{guard:true},{agent:false},{service:false},{ready:false},{delegate:false},{found:false},{prepareThrows:true}])
      await compare({gate,...settings});
  console.log("Recorded "+log.write()+" approval/dispatch observations in "+calls+" in-memory calls.");
})().catch(e=>{console.error(e);process.exitCode=1;});
