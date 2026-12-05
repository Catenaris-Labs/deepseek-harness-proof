// Exercise normal error handling without a provider or external listener.
module.exports=async function compareFailures({compiler,pi,out,dir,Manager,history,stamp,now}){
  const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
  const {methods,core,exportsOf,comp}=require("./pi-compaction-source.cjs")(compiler,pi);
  const {oracle,literal}=require("./oracle.cjs");
  const defs=["open PiCompactionFailure PiFailureData PiCheckpointEvent PiSessionWrite PiBranchFile Lean Fork",
    "private def json (s : String) := (Json.parse s).toOption.getD .null",
    "private def store (rows : List Json) (leaf : String) : PiSessionWrite.Store := ⟨⟨rows,rows.foldl indexEntry (fun _ => none),some leaf,true⟩,some rows⟩",
    "private def millis (_ : String) : Json := toJson ("+now+" : Nat)",
    "private def memoryView (e : Effect) := toJson [toJson e.session.rows,toJson e.session.leaf,toJson (e.session.index \"fresh\"),toJson e.session.flushed]",
    "private def fileView : FileEvidence → Json | .unknown => toJson \"unknown\" | .known rows => toJson rows"];
  const checks=oracle(out,"PiCompactionFailureObservations","PiCompactionFailure",defs);
  const json=x=>"(json "+literal(JSON.stringify(x))+")";
  const source=core("agent-session");
  const {estimateMessagesTokens}=exportsOf(source,["estimateMessagesTokens"],{estimateTokens:comp.estimateTokens});
  let stage;
  const message="synthetic operation failure";
  const fail=()=>{throw Error(message);};
  const Agent=methods(source,["compact","_runAutoCompaction","_clearManualCompactionState","_emit","_emitSessionCompactFailed"],{
    prepareCompaction:(...args)=>stage==="prepare"?fail():comp.prepareCompaction(...args),
    estimateMessagesTokens:messages=>stage==="estimate"?fail():estimateMessagesTokens(messages)
  });
  let count=0, receipts=0, afterWrite=0;
  async function trial(reason,point,handler,aborted){
    stage=point;
    const rows=history(count%2===1),leaf=rows.at(-1).id;
    const file=path.join(dir,"failure-"+count+".jsonl");
    fs.writeFileSync(file,rows.map(r=>JSON.stringify(r)+"\n").join(""));
    const sm=Object.assign(new Manager(),{fileEntries:[...rows],byId:new Map(rows.slice(1).map(e=>[e.id,e])),leafId:leaf,
      flushed:true,persist:true,sessionFile:file});
    const ref=comp.prepareCompaction(sm.getBranch(),{keepRecentTokens:0});
    assert.ok(ref);
    let appended=false;
    sm.appendCompaction=(...args)=>{const id=Manager.prototype.appendCompaction.apply(sm,args);appended=true;return id;};
    sm.getEntries=()=>point==="snapshot"&&appended?fail():Manager.prototype.getEntries.call(sm);
    if(point==="append")sm._persist=fail;
    const observed=[];
    const agent=Object.assign(new Agent(),{model:{id:"fixture"},settingsManager:{getCompactionSettings:()=>({keepRecentTokens:0})},
      sessionManager:sm,agent:{hasQueuedMessages:()=>false},abort:async()=>{},_resolveIdleWaitIfIdle:()=>{},
      _eventListeners:[e=>{if(e.type!=="compaction_start")observed.push(e);}],
      _extensionRunner:{hasHandlers:k=>handler&&k==="session_compact_failed",emit:async e=>{observed.push(e);}},
      _runDefaultCompaction:async(p)=>{
        if(point==="generate")fail();
        if(point==="checkSignal")controller().abort();
        return {summary:"fixed summary",firstKeptEntryId:p.firstKeptEntryId,tokensBefore:p.tokensBefore};
      },
      _refreshFinalizedContext:()=>{if(point==="refresh"){if(aborted)controller().abort();fail();}}
    });
    const controller=()=>agent._compactionAbortController??agent._autoCompactionAbortController;
    if(reason==="manual")await assert.rejects(agent.compact(),e=>e.message===message||e.message==="Compaction cancelled");
    else assert.equal(await agent._runAutoCompaction(reason,reason==="overflow"),false);
    const physical=fs.readFileSync(file,"utf8").trimEnd().split("\n").map(l=>JSON.parse(l));
    const committed=["snapshot","refresh","estimate"].includes(point);
    assert.equal(physical.length,rows.length+Number(committed));
    if(committed)afterWrite++;
    receipts+=observed.length;
    const route=reason==="manual"?".manual":reason==="overflow"?"(.overflow true)":"(.threshold false)";
    const s="base"+count, row="row"+count, result="result"+count++;
    defs.push("private def "+s+" := store ["+rows.map(json).join(",")+"] "+literal(leaf));
    defs.push("private def "+row+" := (fromLeaf millis "+(rows.length+1)+" "+s+'.session "fresh" '+literal(stamp)+
      ' "fixed summary" (some '+literal(ref.firstKeptEntryId)+") "+ref.tokensBefore+" none none (some (toJson false))).getD .null");
    defs.push("private def "+result+" := failure "+route+" ."+point+" ⟨"+[aborted||point==="checkSignal",false,false,handler,literal(message)].join(",")+"⟩ "+s+" "+row);
    const memory=[sm.fileEntries,sm.leafId,sm.byId.get("fresh")??null,sm.flushed];
    checks.observe("("+result+".map (fun x => memoryView x.1) == some "+json(memory)+")",true);
    checks.observe("("+result+".map (fun x => toJson x.2) == some "+json(observed)+")",true);
    checks.observe("("+result+".map (fun x => fileView x.1.file) == some "+json(point==="append"?"unknown":physical)+")",true);
  }
  for(const reason of ["manual","threshold","overflow"]){
    for(const point of ["prepare","generate","checkSignal","append","snapshot","refresh","estimate"]){
      for(const handler of [false,true])await trial(reason,point,handler,false);
    }
    await trial(reason,"refresh",true,true);
  }
  console.log(checks.write()+" compaction failure comparisons over "+count+" stock calls, "+afterWrite+
    " with a completed append and "+receipts+" recorded failure events.");
};
