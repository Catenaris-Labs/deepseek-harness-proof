// The caller installs the source JSONL tracker and checkpoint policy and gives
// this test their real flush callbacks and the offline filesystem observer.
const assert=require("node:assert/strict");
const {literal,oracle}=require("./oracle.cjs");

module.exports=function compare(compiler,dsh,out){
  const {Service,Slot}=require("./native-approval-fixture.cjs")(compiler,dsh);
  const defs=["open ApprovalLog ApprovalCheckpoint Checkpoint Lean",
    'private def j (s : String) := (Json.parse s).toOption.getD .null',
    'private def logOf (s : String) := Fork.arr (j s)'];
  const check=oracle(out,"ApprovalCheckpointObservations","ApprovalCheckpoint",defs);
  const routed=oracle(out,"JournalRouteApprovalObservations","JournalRoute",defs);
  const json=v=>"(j "+literal(JSON.stringify(v))+")";
  let scenario=0;
  async function run({c,session,store,writer,writes,ops,exec,hooks,atHold,releaseHold}){
    const label="apDisk"+scenario++,initial=session.log.slice();
    const committed=session.append.bind(session);
    session.append=(tag,data)=>{if(c.reject===tag)throw Error("fixture append rejection");return committed(tag,data);};
    const other={type:"session/title",data:{title:"while waiting"},seq:initial.length+1,time:1};
    const reply=c.reply??"allowed-once",api=new Service();
    api.approvalStateOf=()=>({turnOpen:true});api.effectivePolicy=()=>"ask";
    api.ctx={waterfall:async()=>{session.append(other.type,other.data);if(c.split)await store.flush(session);return reply;}};
    let entered=0,bodyCursor;
    const slot=new Slot();
    slot.createExecution=()=>({kind:"ready",exec});
    slot.cancellationStates=new WeakMap([[exec,{callerSignal:exec.signal,bodyInvoked:false}]]);
    slot.deferredContexts=new WeakMap([[exec,[]]]);
    slot.tools={checkGuards:()=>undefined};
    slot.ctx={get:()=>api,waterfall:async(_,event,ctx,next)=>event==="tools/pre-execute" ?
      {kind:"ask"} : hooks.get("tools/execute")[0](ctx,next)};
    slot.resolveExecution=()=>({execute:()=>{entered++;bodyCursor=writer.state.cursor;return {content:[]};}});
    slot.createSuccessResult=(_e,_t,v)=>v;slot.normalizeDispatchResult=(_e,v)=>v;slot.materializeFinalResult=v=>v;
    const tool=(async()=>{const p=await slot.prepare(exec);if(p.kind==="dispatch")await slot.dispatch(p.exec);})();
    const question='(⟨true,true,"ask",false,false,false,'+literal(reply)+'⟩ : Approval.Question)';
    const st='(⟨true,false,false,false,false,false,true,false,true⟩ : Approval.Stages)';
    defs.push("private def "+label+"L := logOf "+literal(JSON.stringify(initial)));
    const state="({buffered := "+label+"L} : AuditQueue.State Json)";
    const success="(fun _ => Status.ok)";
    const middle="[.publish "+json(other)+(c.split?",.beginWrite,.finishWrite "+c.existing+" "+success:"")+"]";
    const askOK=c.reject!=="approval/asked",decisionOK=c.reject!=="approval/decided";
    const invokes=askOK && decisionOK && reply==="allowed-once";
    const args=' "fixture-request" ⟨"fixture","call",none⟩ '+question+" "+st+" (toJson 1) (toJson 1) true "+askOK+" "+decisionOK;
    const native="(native "+label+"L (published "+middle+")"+args+")";
    function observe(waiting){
      const status=waiting?"waiting":c.fail?"failed":"ok",point=waiting?c.hold:c.fail;
      const fs=point?"(fun op => if op = "+literal(point)+" then Status."+status+" else .ok)":success;
      const after=invokes?"[.beginWrite,.finishWrite "+(c.split||c.existing)+" "+fs+"]":"[]";
      const plan="(script "+label+"L "+middle+" "+after+args+")";
      const ack=writer.state.cursor;
      const rows=writes.flat().slice(0,ack);
      // A write that has returned before a failed/pending sync is not a receipt.
      assert.equal(rows.length,ack);
      check.observe("toJson ((receipts "+state+" "+plan+").flatMap Receipt.rows) == "+json(rows),true);
      check.observe("toJson "+native+".1 == "+json(session.log),true);
      const listeners="[.jsonl true ."+status+" .ok"+(c.otherFail?",.other .failed":"")+"]";
      check.observe("allowed "+state+" "+plan+" "+listeners+" true false "+native+".2",entered===1);
      const sid=literal(session.id),cut="("+plan+".length - "+(invokes?2:0)+")";
      const lift="(JournalRoute.onWriter "+sid+" 0)";
      const before="([.registry "+sid+" .claim,.registry "+sid+' (.adopt "write" 0)] ++ ('+plan+".take "+cut+").map "+lift+")";
      const during="(("+plan+".drop "+cut+").map "+lift+")";
      const empty="(fun _ => JournalRoute.Slot.free)";
      const trace="(JournalRoute.diskTrace 0 "+empty+" ("+before+" ++ "+during+"))";
      routed.observe("toJson ((receipts "+state+" "+trace+").flatMap Receipt.rows) == "+json(rows),true);
      routed.observe(native+".2 && JournalRoute.gate (fun _ => "+state+") "+empty+" "+sid+" "+
        before+" "+during+(c.otherFail?" [.failed]":" []")+" ."+status+" .ok true false",entered===1);
      if(entered){
        assert.equal(bodyCursor,session.log.length);
        assert.deepEqual(rows,session.log);
        assert.ok(ops.includes("file-sync"));
      }
    }
    if(c.hold){await atHold;observe(true);releaseHold();}
    await tool;observe(false);
  }
  return {run,write:()=>{const count=check.write();console.log("Routed native approval observations:",routed.write());return count;}};
};
