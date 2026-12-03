// The actual approval service, preparation and dispatch run in one call.
// Fixtures supply policy/UI decisions and a tool whose only effect is a count.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {literal,oracle} = require("./oracle.cjs");
const log = oracle(out,"ApprovalObservations","Approval");
const audit=oracle(out,"ApprovalEntryObservations","ApprovalLog",["open ApprovalLog Lean",
  'private def snapshot (p : List Json × Bool) := toJson [toJson p.1,toJson p.2]',
  'private def json (s : String) := (Json.parse s).toOption.getD .null']);
const {Service,Slot}=require("./native-approval-fixture.cjs")(compiler,dsh);
let calls=0;
async function compare(settings) {
  const {gate="ask",policy="ask",reply="allowed-once",timing="normal",service=true,agent=true,
    guard=false,ready=true,delegate=true,found=true,prepareThrows=false,openTurn=true,failAppend}=settings;
  const controller=new AbortController(), signal=controller.signal;
  const events=[],session={append:(tag,data)=>{
    if(failAppend===tag)throw Error("fixture precommit failure");
    events.push({tag,data});
  }};
  const approval=new Service();
  approval.approvalStateOf=()=>({turnOpen:openTurn});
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
  const askedCommitted=sawQuestion && openTurn && failAppend!=="approval/asked";
  const decidedCommitted=askedCommitted && failAppend!=="approval/decided";
  assert.deepEqual(events.map(e=>e.tag),decidedCommitted ? ["approval/asked","approval/decided"] : askedCommitted ? ["approval/asked"] : []);
  if(decidedCommitted) {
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
  if(openTurn && !failAppend)log.observe("HarnessSecurity.Approval.admitsBody "+literal(gate)+" "+q+" "+stages,entries === 1);
  if(gate==="ask"){
    const rows=events.map(({tag,data},seq)=>({type:tag,data,seq,time:0}));
    audit.observe('snapshot (native [] [] "fixture-request" ⟨"fixture","slot",none⟩ '+q+" "+stages+
      " (toJson 0) (toJson 0) "+openTurn+" "+(failAppend!=="approval/asked")+" "+(failAppend!=="approval/decided")+
      ") == (json "+literal(JSON.stringify([rows,entries===1]))+")",true);
  }
  calls++;
}
(async()=>{
  for(const policy of ["ask","never"]) for(const reply of ["allowed-once","rejected","cancelled","unavailable","other","throws"])
    for(const timing of ["normal","onEntry","beforeQuestion","race","atBody"]) await compare({policy,reply,timing});
  for(const gate of ["allow","deny","ask","cancel"])
    for(const settings of [{},{guard:true},{agent:false},{service:false},{ready:false},{delegate:false},{found:false},{prepareThrows:true}])
      await compare({gate,...settings});
  for(const settings of [{openTurn:false},{failAppend:"approval/asked"},{failAppend:"approval/decided"}])
    for(const reply of ["allowed-once","rejected"])await compare({...settings,reply});
  console.log("Native ask entry and audit observations:",audit.write());
  console.log("Recorded "+log.write()+" approval/dispatch observations in "+calls+" in-memory calls.");
})().catch(e=>{console.error(e);process.exitCode=1;});
