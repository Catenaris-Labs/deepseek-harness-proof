// Drive the stock claim command on a real relay recipient log. Each cut is
// materialized and appended by the JSONL backend and opened by a fresh reader.
const assert=require("node:assert/strict"),fs=require("node:fs/promises"),path=require("node:path");
const {randomBytes}=require("node:crypto");
const {literal:L,oracle}=require("./oracle.cjs");
module.exports=function replayFixture(compiler,root,out,relayDefs) {
  const {file,methods,declarations,load}=require("./source-fixture.cjs")(compiler,root);
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const fixture=require("./session-format-fixture.cjs")(compiler,root);
  const {Session,format,zstd}=fixture,reader=require("./cold-reader-fixture.cjs")(compiler,root,fixture);
  const inbox=file("core/agent-loop/src/inbox.ts"),repair=file("core/session/src/repair.ts");
  const queue=file("core/session/src/types.ts");
  const queuedMoveSource=load(declarations(queue,["queuedMoveSource"]),"queuedMoveSource");
  const recoverClass=repair.statements.find(n=>n.name?.text==="ToolCallRecovery").getText();
  const repairFns=load(declarations(repair,["CLOSER_TEXT","TOOL_OUTCOME_UNKNOWN","TOOL_NOT_STARTED","openTurnClosers",
    "interruptedInboxRestores","interruptedTurnClosers"])+recoverClass,"({interruptedTurnClosers,interruptedInboxRestores})",
    {queuedMoveSource,SessionSeq:x=>x,brandString:x=>x,deepFreeze:load(declarations(file("util/values/src/index.ts"),["deepFreeze"]),"deepFreeze")});
  const source=inbox.statements.flatMap(n=>n.declarationList?.declarations||[]).find(n=>n.name.text==="inboxProjectionDefinition");
  const projection=source.initializer.expression.properties.find(n=>n.name?.text==="apply");
  const fold=load("const projection={"+projection.getText()+"}","projection.apply",{queuedMoveSource});
  const getters=["nextTurn","nextStep"].map(name=>only(inbox,n=>ts.isGetAccessorDeclaration(n)&&n.name.getText()===name).getText()).join("\n");
  const Driver=methods(file("core/agent-loop/src/agent.ts"),["preStep","step"],{assembleContextFor:()=>({}),renderContextSections:()=>[],renderPrompt:()=>""});
  const Inbox=load("class Inbox {"+getters+["claim","mutate","splice","steerQueued"].map(name=>
    only(inbox,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name).getText()).join("\n")+"}","Inbox");
  const Disk=methods(file("session/session-persistence-jsonl/src/index.ts"),["persistBatch","materialize","materializePosix","syncDirPosix",
    "writeSyncedTempFile","encodeMaterialization","encodeEventBatch","appendLines","rollbackAppend"],{...format,...zstd,...fs,dirname:path.dirname,randomBytes});
  const extra=[`open Lean ColdRestore RelayReplay
private def json (s : String) := (Json.parse s).toOption.getD Json.null
private def pendingIds (s : ColdRestore.Inbox) := #[s.nextStep.map (fun m => Fork.txt m "id") |>.toArray,s.nextTurn.map (fun m => Fork.txt m "id") |>.toArray]
private def remembered (id : String) (p : ColdRestore.Inbox × List ClaimEdit) :=
  ((latest id p.2).join.map (fun c => #[c.target,Fork.txt c.message "id",Fork.txt (Fork.val c.message "source") "senderSessionId"])).toList.toArray`];
  // Relay call definitions come from the same executed tool fixtures.
  const defs=[],checks=oracle(out,"RelayReplayObservations","RelayReplay",defs),cache=new Map();
  const jsTerm=v=>{const raw=JSON.stringify(v);if(!cache.has(raw)){
    const n="claimJson"+cache.size;extra.push("private def "+n+" := json "+L(raw));cache.set(raw,n);
  }return cache.get(raw);};
  const list=rows=>"["+rows.map(jsTerm).join(",")+"]";
  const foldRows=rows=>rows.reduce(fold,{"next-step":[],"next-turn":[]});
  let serial=0,snapshots=0;
  async function exercise(call,base,msg,variant,name,seqBefore){
    if(!((variant==="normal"&&["lead","child"].includes(name))||variant==="target-aborted"))return;
    const dir=await fs.mkdtemp(path.join(out,"relay-replay-"));
    try{
      for(const scenario of ["claim","admit","cancel","move","step-end","turn-end","reinsert","reentrant","same-id-admit","reclaimed","split-claim","live-enter","live-filter","live-context","live-reject"]){
        const session=Session.fromRestore(base.id,base.snapshotEvents(),base.header,0,"detached");
        session.append("turn/start",{turn:1});
        let state=foldRows(session.snapshotEvents()),seenClaims=[],onSplice;
        const inbox=Object.assign(new Inbox(),{readState:()=>state,dispatch:{emit(tag,payload){
          if(tag==="agent/inbox/claimed")seenClaims.push(payload.message.id);
        }},session:{append(tag,data){
          const ev=session.append(tag,data);state=fold(state,ev);onSplice?.();return ev;
        }}});
        const prefix=path.join(dir,scenario);
        const compression=scenario==="move"||variant==="target-aborted"?"zstd":"none";
        const disk=Object.assign(new Disk(),{root:prefix,compression,coldLogMemo:new Map(),tracker:{materialized(){}},
          ensureRootEncoding:async()=>{},rejectExistingLog:async()=>{},rejectOppositeArtifact:async()=>{}});
        const dest=format.logPath(prefix,base.header.cwd,base.id,compression);
        let cursor=0;
        async function snap(events=session.snapshotEvents()){
          await fs.mkdir(prefix,{recursive:true});
          if(cursor<events.length)await disk.persistBatch(base.header,events.slice(cursor),cursor>0,0);
          cursor=events.length;
          const stored=await reader(prefix,compression).readStoredLog(dest,base.id);
          assert.deepEqual(stored.events,events);
          const log="claimLog"+(++serial);extra.push("private def "+log+" : List Json := "+list(stored.events));
          const tr="(trace {} "+log+")",actual=foldRows(stored.events);
          const closers=repairFns.interruptedTurnClosers(stored.events);
          const outstanding=repairFns.interruptedInboxRestores(stored.events).flatMap(g=>g.inserted.filter(m=>m.id===msg.id)
            .map(m=>[g.target,m.id,m.source.senderSessionId]));
          checks.observe("("+tr+".map (fun p => pendingIds p.1)).toList.toArray",[[actual["next-step"].map(m=>m.id),actual["next-turn"].map(m=>m.id)]]);
          checks.observe("("+tr+".map (remembered "+L(msg.id)+")).toList.toArray",[outstanding]);
          checks.observe("(ColdRestore.repair "+log+" == some "+list(closers)+")",true);
          // Compare the entire authored row, including body and source, with
          // the physical event at its original position on every reopen.
          const placed="Relay.acknowledgedRow "+call+" [\"earlier\"] [] "+L(variant==="target-aborted"?"running":"idle")+" "+(variant==="target-aborted")+" "+seqBefore;
          const t=jsTerm(stored.events[seqBefore].time);
          checks.observe("(("+placed+").map (fun p => publication p.1 p.2 "+t+") == "+log+"["+seqBefore+"]?)",true);
          snapshots++;
          return closers;
        }
        await snap();
        if(scenario==="move"&&state["next-turn"].length)inbox.steerQueued(state["next-turn"][0].id,false);
        if(scenario==="cancel"){inbox.splice("next-step",0,inbox.nextStep.length,[]);inbox.splice("next-turn",0,inbox.nextTurn.length,[]);}
        const t=scenario==="reinsert"?"next-step":"next-turn",initialStep=[...inbox.nextStep];
        let turnAtRead=[...inbox.nextTurn];
        if(scenario==="reentrant"&&initialStep.length){
          onSplice=()=>{onSplice=undefined;inbox.splice("next-turn",0,0,[{...msg,id:"during-splice"}]);turnAtRead=[...inbox.nextTurn];};
        }
        let middle;
        if(scenario==="split-claim")onSplice=()=>{onSplice=undefined;middle=session.snapshotEvents();};
        const taken=[];
        let batch;
        if(scenario.startsWith("live-")){
          const asContext=id=>({id,role:"user",source:{kind:"runtime-context",form:"notice"},content:[{type:"text",text:id}]});
          const initialContext=scenario==="live-context"?asContext("initial-context"):undefined;
          const refreshed=scenario==="live-context"?asContext("refreshed-context"):undefined;
          let context=initialContext;
          const reached=Error("stopped before provider invocation");
          const pending=new Map();
          const driver=Object.assign(new Driver(),{session,inbox,phase:{kind:"running",turn:1,step:1,abort:new AbortController()},
            model:{current:()=>({})},loopCtx:{tools:{resolve:async()=>({dispose(){}})},systemPrompt:{assemble:async()=>({tools:[]}),refreshContext:()=>({})}},
            runtimeContext:{project:()=>context},systemPrompt:{project:()=>[]},prepareRequest:async()=>({}),
            dispatch:{async waterfall(_event,payload,fallback){
              batch=payload.messages;
              const decision=await fallback();
              if(scenario==="live-filter")return {...decision,messages:decision.messages.filter(m=>m.id!==msg.id)};
              if(scenario==="live-reject")return {kind:"reject"};
              return decision;
            }},toolsChanged:()=>false,buildRequest(){throw reached;}});
          const decision=await driver.preStep(t,{turn:1,step:1},pending);
          assert.deepEqual([...pending.values()].map(x=>x.message.id),seenClaims);
          if(decision.kind==="enter"){
            if(scenario!=="live-filter")checks.observe("(defaultDecision "+list(batch)+" "+(initialContext?"(some "+jsTerm(initialContext)+")":"none")+" == "+list(decision.messages)+")",true);
            context=refreshed;
            session.append("step/start",{turn:1,step:1});
            const start=session.seq;
            await assert.rejects(driver.step(decision,pending),err=>err===reached);
            const admitted=session.snapshotEvents(start).filter(e=>e.type==="user/message").map(e=>e.data);
            checks.observe("(attempt true "+list(decision.messages)+" "+(refreshed?"(some "+jsTerm(refreshed)+")":"none")+" == "+list(admitted)+")",true);
            assert.equal(pending.size,0);
            await snap();
            session.append("step/end",{turn:1,step:1});
          }
        }else{
          batch=inbox.claim(t,1,(target,m)=>taken.push([target,m.id]));
          assert.deepEqual(taken.map(x=>x[1]),seenClaims);
        }
        assert.deepEqual(seenClaims,batch.map(m=>m.id));
        checks.observe("((liveClaim "+L(t)+" "+list(initialStep)+" "+list(turnAtRead)+" : List Json) == "+list(batch)+")",true);
        if(middle)await snap(middle);
        if(["same-id-admit","reclaimed"].includes(scenario)&&!batch.some(m=>m.id===msg.id))assert.ok(inbox.claim("next-turn",1).some(m=>m.id===msg.id));
        if(scenario==="same-id-admit")session.append("user/message",{...msg,content:[{type:"text",text:"different"}]},{surfaceOp:"append"});
        if(scenario==="reclaimed"){inbox.splice("next-step",0,0,[{...msg,content:[{type:"text",text:"later occurrence"}]}]);inbox.claim("next-step",1);}
        if(scenario==="admit"&&batch.length)session.append("user/message",batch[0],{surfaceOp:"append"});
        if(scenario==="step-end"){session.append("step/start",{turn:1,step:1});session.append("step/end",{turn:1,step:1});}
        if(scenario==="turn-end")session.append("turn/end",{turn:1,reason:{kind:"completed"}});
        if(scenario==="reinsert"&&batch.length)inbox.splice("next-step",0,0,batch);
        const closers=await snap();
        // Reopen after each individually committed repair row, including
        // the gap between restoring the two queues and closing the turn.
        for(const ev of closers){session.append(ev.type,ev.data);await snap();}
      }
    }finally{await fs.rm(dir,{recursive:true,force:true});}
  }
  return {exercise,finish(){defs.push(...relayDefs,...extra);console.log("Relay replay: "+checks.write()+" checks, "+snapshots+" disk reopens");}};
};
