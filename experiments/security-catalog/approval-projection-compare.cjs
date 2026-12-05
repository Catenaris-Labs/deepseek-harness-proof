// Read the registry's full approval row on fresh Session objects, then call
// the original service. Isolate each probe so its audit events stay local.
module.exports = function fixture({compiler,dsh,out,sharedDefs,cache,approval,session}) {
  const assert = require("node:assert/strict");
  const {file,methods,declarations,load} = require("./source-fixture.cjs")(compiler,dsh);
  const {oracle,literal} = require("./oracle.cjs");
  const tree = file("interaction/user-approval/src/index.ts");
  const Service = methods(tree,["request","decide","effectivePolicy","overrideOf","approvalStateOf"],{
    brandString:x=>x,randomUUID:()=>"fixture",scopeTarget:()=>undefined,
    OUTCOMES:load(declarations(tree,["OUTCOMES"]),"OUTCOMES")});
  const compareDispatch = require("./restored-dispatch-compare.cjs")(compiler,dsh,Service,approval);
  const definitions = [
    'open PresetHistory PolicyHistory PolicyCache PolicyPersistence ApprovalProjection',
    'private def h : Header := ⟨4,12,some "/fixture",false,0⟩',
    'private def stateAt (plan : List PresetHistory.Action) (extra : List Op) := ApprovalProjection.run "target" h (plan.flatMap (operations "target") ++ extra)',
    'private def readAt (s : ProjectionState Value) := prepared applyEvent initial 1 s.slot.memory "target" h (numbered 0 s.events)',
    'private def view (v : Value) := #[v.policy.getD "unset",toString v.turnOpen]',
    'private def inspect (s : ProjectionState Value) := match readAt s with | .ok _ v => view v | _ => #["error"]',
    'private def saved (s : ProjectionState Value) := ((s.slot.memory.bind (fun r => r.row.parsed)).map view).getD #[]',
    'private def askAt (s : ProjectionState Value) (between : List E) (cfg : Option String) (allowAsk allowDecision : Bool) := match readAt s with | .ok _ v => (requestAt s.events between v cfg ⟨true,true,"",false,false,false,"allowed-once"⟩ ⟨"fixture","read",none,none⟩ [] [] .null .null allowAsk allowDecision).getD "unreturned" | _ => "error"'
  ];
  definitions.push(`private def restoredBodies (s : ProjectionState Value) (gate policy : String) (decisionOK : Bool)
      (gs : List RestoredDispatch.Guard) (suppressed cancel found : Bool) :=
    match readAt s with
    | .ok _ v =>
      let a : RestoredDispatch.Attempt := ⟨s.events,[⟨"approval/policy","",policy⟩],v,none,
        ⟨true,true,"",false,false,false,"allowed-once"⟩,⟨"fixture","read",some "slot",none⟩,true,decisionOK⟩
      RestoredDispatch.bodies gate a ⟨true,false,false,false,false,false,true,false,true⟩ gs
        ⟨"",true,[⟨"execute",true,true⟩],if suppressed then [] else [0],cancel,found⟩
    | _ => 0`);
  const audit = oracle(out,"ApprovalProjectionObservations","RestoredDispatch",definitions);
  const ev = e => "⟨"+[e.type,"",e.data.policy??""].map(literal).join(",")+"⟩";
  const turn = kind => ({type:"turn/"+kind,data:{}});
  const flip = policy => ({type:"approval/policy",data:{policy}});
  const array = s => [s.policy ?? "unset",String(s.turnOpen)];
  function reopen(source,events,reader) {
    const s=session(source.id,events);
    s.header=source.header;
    reader.hydratePrepared(s,s.snapshotEvents());
    return s;
  }
  async function inspect(plan,source,full) {
    const sample="approvalPlan"+definitions.length;
    definitions.push("private def "+sample+" : List PresetHistory.Action := ["+plan.join(",")+"]");
    const term="(stateAt "+sample+" [])";
    const row=cache.table.get(source.id)?.rows.approvalState;
    audit.observe("saved "+term,row ? array(row.val) : []);
    const onOpen=reopen(source,source.snapshotEvents(),cache);
    audit.observe("inspect "+term,array(approval.stateOf(onOpen)));
    if (!full) return;

    // Publish into a separate table so observing a true turnOpen on disk does
    // not alter the original RPC schedule or its outstanding writes.
    const table=new Map([[source.id,cache.table.get(source.id)]]);
    const local=Object.assign(Object.create(Object.getPrototypeOf(cache)),cache,{
      table:{get:key=>table.get(key),put:async(key,v)=>{table.set(key,v);}},
      ctx:{...cache.ctx,sessions:{get:()=>onOpen,flush:async()=>{}}}});
    onOpen.append("turn/start",{});
    await local.write(onOpen);
    const openOps=['.append '+ev(turn("start")),'.live 100','.settle 100 (some .acknowledged)'];
    const openTerm="(stateAt "+sample+" ["+openOps.join(",")+"])";
    audit.observe("saved "+openTerm,array(table.get(source.id).rows.approvalState.val));
    await compareDispatch(audit,openTerm,()=>reopen(source,onOpen.snapshotEvents(),local));
    for (const [closed,between,cfg,fail] of [
      [false,[],undefined],[false,[],"never"],[false,[flip("never")],"ask"],
      [false,[flip("ask"),turn("end")],"never"],[true,[],"ask"],
      [false,[],undefined,"approval/asked"],[false,[flip("ask")],undefined,"approval/decided"]
    ]) {
      const events=onOpen.snapshotEvents().slice(), ops=openOps.slice();
      if (closed) { events.push(turn("end")); ops.push(".append "+ev(turn("end"))); }
      const exam=reopen(source,events,local);
      const probe="(stateAt "+sample+" ["+ops.join(",")+"])";
      audit.observe("inspect "+probe,array(approval.stateOf(exam)));
      const api=Object.assign(new Service(),{config:{policy:cfg},approvalProjectionHandle:approval,
        ctx:{waterfall:async()=>"allowed-once"}});
      const append=exam.append.bind(exam);
      const fault=Error("fixture append rejected");
      exam.append=(tag,data)=>{
        if(tag===fail) throw fault;
        const r=append(tag,data);
        if(tag==="approval/asked") for(const e of between) append(e.type,e.data);
        return r;
      };
      let answer="unreturned";
      try {answer=await api.request({agent:{session:exam},toolName:"read"});}
      catch(e){assert.ok(e===fault || (closed && /outside an open turn/.test(e.message)));}
      const conf=cfg===undefined?"none":"(some "+literal(cfg)+")";
      audit.observe("askAt "+probe+" ["+between.map(ev).join(",")+"] "+conf+" "+
        (fail!=="approval/asked")+" "+(fail!=="approval/decided"),answer);
    }
  }
  return {inspect,finish(){
    definitions.splice(0,0,...sharedDefs.filter(line=>line.startsWith("private def request")));
    console.log("Recorded "+audit.write()+" restored approval projection and request observations.");
  }};
};
