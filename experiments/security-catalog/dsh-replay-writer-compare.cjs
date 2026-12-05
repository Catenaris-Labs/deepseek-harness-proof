// Run the stock request binder, event translator, assistant stream, step settlement,
// Session.append, stock restore and replay importer on synthetic SDK events.
const assert = require("node:assert/strict");
const {createHash,randomBytes} = require("node:crypto");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const native = require("./pinned-image-module.cjs")(compiler,dsh);
const {oracle} = require("./oracle.cjs");
const {chunkTerm}=require("./dsh-block-assembly-compare.cjs");
const {eventTerm}=require("./dsh-sdk-compare.cjs");

let tick=0,messageId=0;
class FixtureDate extends Date { static now(){return ++tick;} }
const randomUUID=()=>"00000000-0000-4000-8000-"+String(++messageId).padStart(12,"0");
const fixture=require("./session-format-fixture.cjs")(compiler,dsh,FixtureDate);
const {Session,session,stockProjections,format,zstd}=fixture;
const fs=require("node:fs/promises"),path=require("node:path");
const reader=require("./cold-reader-fixture.cjs")(compiler,dsh,fixture);
const Disk=methods(file("session/session-persistence-jsonl/src/index.ts"),
  ["persistBatch","materialize","materializePosix","syncDirPosix","writeSyncedTempFile",
   "encodeMaterialization","encodeEventBatch","appendLines","rollbackAppend"],
  {...format,...zstd,...fs,dirname:path.dirname,randomBytes});
const {installCheckpoint}=require("./waterfall-fixture.cjs")(compiler,dsh);

async function reopen(header,rows){
  const root=await fs.mkdtemp(path.join(out,"writer-journal-"));
  const compression=histories%2===0?"none":"zstd";
  try{
    const disk=Object.assign(new Disk(),{root,compression,coldLogMemo:new Map(),tracker:{materialized(){}},
      ensureRootEncoding:async()=>{},rejectExistingLog:async()=>{},rejectOppositeArtifact:async()=>{}});
    await disk.persistBatch(header,rows.slice(0,-1),false,0);
    await disk.persistBatch(header,rows.slice(-1),true,0);
    const cold=await reader(root,compression).readStoredLog(format.logPath(root,header.cwd,header.id,compression),header.id);
    assert.deepEqual(cold.events,rows);
    return Session.fromRestore(header.id,cold.events,cold.meta,cold.inheritedEventCount,cold.eventState,stockProjections);
  }finally{await fs.rm(root,{recursive:true,force:true});}
}
const dir="llm/llm-pi-ai/src/";
class LlmError extends Error {
  constructor(msg,code){super(msg);this.code=code;}
  static fromFailure(f){return new LlmError(f.message,f.code);}
}
const util=native("util/values/src/index.ts","deepFreeze,snapshotJsonValue,assertNever");
const checkpointFixture=require("./sdk-journal-fixture.cjs")({file,methods,load,declarations,fixture,Disk,reader,installCheckpoint,util,out,compiler,dsh});
const brandString=s=>s;
const {createAssistantMessage,createToolResultMessage}=native("llm/llm/src/message.ts","createAssistantMessage,createToolResultMessage",{...util,brandString,randomUUID});
const {BlockAssembler}=native("llm/llm/src/assembler.ts","BlockAssembler",{...util,brandString,createAssistantMessage});
const {AssistantStreamAccumulator}=native("llm/llm/src/assistant-stream.ts","AssistantStreamAccumulator",{...util,BlockAssembler});
const {AssistantStreamAttempt}=native("core/agent-loop/src/assistant-stream.ts","AssistantStreamAttempt",{Date:FixtureDate,brandString,BlockAssembler,AssistantStreamAccumulator});
const {toPiReplayState,toPiAssistant}=native(dir+"replay.ts","toPiReplayState,toPiAssistant",{LlmError});
const {toStreamChunks}=native(dir+"stream.ts","toStreamChunks",{toPiReplayState,LlmError,brandString,
  isContextOverflow:()=>false,isContextWindowExceededError:()=>false,isQuotaExceededError:()=>false,EMPTY_RESPONSE_CODE:"EMPTY_RESPONSE"});
const hashes=new Map();
function recordHash(algorithm){
  const actual=createHash(algorithm),parts=[];
  return {update(s){actual.update(s);parts.push(s);return this;},digest(encoding){
    const digest=actual.digest(encoding);hashes.set(parts.join(""),digest);return digest;
  }};
}
const {bindThinkingToPrefix}=native(dir+"prefix-binding.ts","bindThinkingToPrefix",{createHash:recordHash});
const duplicateToolCallError=load(declarations(file("core/tools/src/executor.ts"),["duplicateToolCallError"]),"duplicateToolCallError",{LlmError});
const approvalFor=require("./dsh-sdk-approval-fixture.cjs")(compiler,dsh);
const capture=require("./dsh-sdk-dispatch-fixture.cjs")(compiler,dsh,util,duplicateToolCallError,createToolResultMessage);
const Agent=methods(file("core/agent-loop/src/agent.ts"),["step"],{ToolBatchExecutionError:class extends Error{},AssistantStreamAttempt,duplicateToolCallError,createAssistantMessage,
  renderPrompt:()=>"",assembleContextFor:()=>({}),renderContextSections:()=>[],LlmError});
const usage={input:1,output:2,totalTokens:3,cacheRead:0,cacheWrite:0};
const text={type:"text",text:"visible",textSignature:"text.sig"};
const think={type:"thinking",thinking:"thought",thinkingSignature:"think.sig",redacted:false};
const tool={type:"toolCall",id:"id-1",name:"lookup",arguments:{},namespace:"scope",thoughtSignature:"call.sig"};
const base=[text,tool,think];
const defs=["open DshSdkDispatch DshReplayWriter DshWriterSource DshReplayEnvelope DshThinkingPrefix PiBody"];
const check=oracle(out,"DshWriterObservations","WriterPublication",defs);
const q=JSON.stringify;
function lean(v){
  if(v===null)return "Value.null";
  if(v===undefined)return "Value.undef";
  if(typeof v==="string")return "(.str "+q(v)+")";
  if(typeof v==="number")return "(.num "+v+")";
  if(typeof v==="boolean")return "(.bool "+v+")";
  if(Array.isArray(v))return "(.arr "+list(v)+")";
  return "(.obj ["+Object.entries(v).map(([k,x])=>"("+q(k)+","+lean(x)+")").join(",")+"])";
}
const list=xs=>"["+xs.map(lean).join(",")+"]";
function digestTable(name,entries){
  const key=input=>input.split("\0").map(q).join(" ++ String.singleton (Char.ofNat 0) ++ ");
  defs.push("private def "+name+" (s : String) := ((["+entries.map(([input,digest])=>"("+key(input)+","+q(digest)+")").join(",")+"] : List (String × String)).lookup s).getD "+q(""));
}
const opt=s=>s===undefined?"none":"(some "+q(s)+")";
function block(b,bad){
  if(b.type==="text")return {type:"text",text:b.text};
  if(b.type==="thinking")return {type:"reasoning",text:b.thinking};
  return {type:"tool-call",id:b.id,name:b.name,arguments:bad?"":JSON.stringify(b.arguments)};
}
function* streamBlocks(bs,bad,openRaw,extraClose){
  for(const [i,b] of bs.entries()){
    if(b.type==="toolCall"){
      yield {type:"toolcall_start",contentIndex:i,partial:{content:bs}};
      yield {type:"toolcall_delta",contentIndex:i,delta:openRaw??(bad?"":"{}")};
      if(openRaw!==undefined)continue;
      yield {type:"toolcall_end",contentIndex:i,toolCall:{...b,...bad?{argumentsError:"invalid"}:{}}};
      if(extraClose)yield {type:"toolcall_end",contentIndex:i,toolCall:{...b,id:"later",name:"later",arguments:{permit:false}}};
    }else{
      yield {type:b.type+"_end",contentIndex:i,content:b.text??b.thinking};
    }
  }
}
let histories=0,messages=0,attempts=0,restored=0,checkpointReads=0;
async function observe(options={}){
  const {bs=base,final=bs,stop="toolUse",route="anthropic-messages",terminal="done",bad=false,
    cancel,sourceModel="alias",sourceProvider="local",system="writer fixture"}=options;
  const requested=Object.hasOwn(options,"requested")?options.requested:"alias";
  const ctx={systemPrompt:system,messages:[{role:"user",content:"question"}]};
  hashes.clear();
  const sent=bindThinkingToPrefix(ctx,route,new Map(),false,()=>{});
  const m={api:route,model:"upstream-model",provider:"local",responseModel:"native-revision",responseId:"id",providerThinkingLevel:"high",
    stopReason:stop,content:final,usage};
  if(options.minimal){delete m.responseId;delete m.responseModel;delete m.providerThinkingLevel;}
  const abort=new AbortController(), id="writer-"+histories;
  const h={id,cwd:"/fixture",createdAt:0,isSeeded:false,version:session.SESSION_FORMAT_VERSION};
  const open=seed=>Session.fromRestore(id,seed,h,0,"detached",stockProjections);
  const detached=options.replies ? Session.create(id,undefined,h,0,stockProjections) : open([]);
  const records=[],chunks=[],executions=[],prepared=[],bodies=[];
  const web=options.replies && await approvalFor(options.replies,options.reuseID,options.guardID);
  const checkpoint=web && await checkpointFixture(h,detached,web,options.failListener,histories%2?"zstd":"none",options.noWriter);
  const current=checkpoint?.current??detached;
  current.append("turn/start",{turn:1});
  current.append("step/start",{turn:1,step:1});
  const append=current.append.bind(current);
  current.append=(...args)=>{
    if(options.appendFails && args[0]==="assistant/message")throw Error("append fixture");
    const e=append(...args);records.push(e);return e;
  };
  const observedEvents=[];
  async function* sourceEvents(){
    yield* streamBlocks(bs,bad,options.openRaw,options.extraClose);
    if(cancel==="before"){abort.abort();throw abort.signal.reason;}
    if(terminal==="done")yield {type:"done",message:m};
    if(terminal==="error")yield {type:"error",error:m};
  }
  async function* events(){for await(const e of sourceEvents()){observedEvents.push(e);yield e;}}
  const agent=Object.assign(checkpoint?.agent??new Agent(),{step:Agent.prototype.step,phase:{kind:"running",turn:1,step:1,abort},assistantAttemptCounter:0,assistantStreamRevision:0,
    session:current,
    prepareRequest:()=>({config:{},preparedCall:{toolUpdate:"native",stream:()=>toStreamChunks(events(),undefined,abort.signal,requested,sent.digest)}}),
    loopCtx:{systemPrompt:{refreshContext:()=>({})},agentLoop:{config:{maxParallelToolCalls:{get:()=>{if(options.limitFails)throw Error("limit fixture");return 1;}}}},
      tools:capture(executions,prepared,bodies,web)},runtimeContext:{project:()=>undefined},systemPrompt:{project:()=>[]},
    buildRequest:()=>({provider:sourceProvider,model:sourceModel}),dispatch:{waterfall:()=>undefined,emit(_name,{frame}){
      if(frame.type==="end" && options.endFails)throw Error("end fixture");
      if(frame.type==="chunk"){chunks.push(frame.chunk);if(cancel==="after"&&frame.chunk.type==="finish")abort.abort();}
    }}});
  let error;
  try{await agent.step({messages:[],assembly:{tools:[]},selection:{}},new Map());}catch(e){error=e;}finally{if(checkpoint){checkpointReads+=checkpoint.reads;await checkpoint.close();}if(web)await web.close();}
  if(options.appendFails)assert.equal(error?.message,"append fixture");
  if(options.endFails)assert.equal(error?.message,"end fixture");
  if(options.limitFails)assert.equal(error?.message,"limit fixture");
  const assistantRows=records.filter(r=>r.type.startsWith("assistant/"));
  assert.equal(assistantRows.length,options.appendFails?0:1,error?.stack);
  if(executions.length)assert.equal(error,undefined);
  if(bad)assert.equal(executions.length,0,"latched arguments error dispatched tools");
  const event=assistantRows[0];
  const actualMessage=event?.type==="assistant/message";
  if(actualMessage)messages++;else if(event)attempts++;
  const head="dw"+histories++, asm=bs.map(b=>b.type==="toolCall"&&options.openRaw!==undefined?{...block(b,bad),arguments:options.openRaw}:block(b,bad)), part=asm.filter(b=>["text","reasoning"].includes(b.type)&&b.text.trim());
  const finish=chunks.find(c=>c.type==="finish"),kind=finish?.reason.kind??"stop";
  const delivered=terminal==="done"&&cancel!=="before", duplicate=kind!=="max-tokens"&&new Set(bs.filter(b=>b.type==="toolCall").map(b=>b.id)).size<bs.filter(b=>b.type==="toolCall").length;
  const exit=cancel?"interrupted":(!finish?"failed":"complete");
  const checkBody=(xs)=>"("+xs+").map jsText";
  defs.push("private def "+head+"Msg : Value := "+lean(m));
  const hash=head+"Hash", request=head+"Request";
  digestTable(hash,[...hashes]);
  defs.push("private def "+request+" := bindPrefix "+hash+" (fun _ => none) "+q(route)+" false "+lean({systemPrompt:system})+" [⟨0,"+lean(ctx.messages[0])+"⟩]");
  check.observe("("+request+".digest == "+opt(sent.digest)+")",true);
  const args=q(kind)+" "+list(asm)+" "+head+"Msg "+opt(requested)+" "+request+".digest";
  const c="(carries "+delivered+" "+bad+" "+head+"Msg)";
  const raw=head+"Raw";
  defs.push("private def "+raw+" := written "+args+" "+c);
  check.observe(c,finish?.replayState!==undefined);
  if(finish?.replayState){
    check.observe("jsText (envelope (header "+head+"Msg (requestedModel "+head+"Msg "+opt(requested)+") "+opt(sent.digest)+") (marks "+head+"Msg))",q(finish.replayState));
  }
  const count=asm.length===final.length;
  const call="journal ."+exit+" "+q(kind)+" "+duplicate+" "+list(asm)+" "+list(part)+" "+head+"Msg "+opt(requested)+" "+request+".digest "+delivered+" "+bad;
  defs.push("private def "+head+"Event := "+call);
  check.observe("("+head+"Event.isSome && "+!options.appendFails+")",actualMessage);
  const folded=head+"Fold",ev=head+"FromChunks";
  const observedChunks=head+"Observed",sdk=head+"Sdk";
  defs.push("private def "+observedChunks+" : List DshBlockAssembly.Chunk := ["+chunks.map(c=>chunkTerm(c,lean)).join(",")+"]");
  // These adapter fixtures have no capacity limit or classifier match. The SDK
  // oracle exercises the regex tables, numeric capacity leaves, and abort timing.
  const config=sdk+"Config",inputs=sdk+"Events";
  defs.push("private def "+config+" : DshSdkEvents.Config := ⟨⟨none,fun _ _ => false⟩,"+opt(requested)+","+request+".digest,false⟩");
  defs.push("private def "+inputs+" : List DshSdkEvents.Event := ["+observedEvents.map(e=>eventTerm(e,lean)).join(",")+"]");
  defs.push("private def "+sdk+" := DshSdkEvents.drive "+config+" DshSdkEvents.eof {} "+inputs);
  defs.push("private def "+folded+" := DshBlockAssembly.consume "+sdk+".chunks");
  check.observe("("+sdk+".chunks.length == "+observedChunks+".length)",true);
  check.observe("(DshThinkingPrefix.jsText "+folded+".replay == DshThinkingPrefix.jsText (DshBlockAssembly.consume "+observedChunks+").replay)",true);
  defs.push("private def "+ev+" := DshBlockAssembly.chunkJournal "+folded+" ."+exit);
  const sentBatch=head+"Batch";
  defs.push("private def "+sentBatch+" := batch "+sdk+" "+Boolean(cancel)+" "+!(options.appendFails||options.endFails)+" "+!options.limitFails);
  check.observe("("+sentBatch+".toList.map (fun calls => (calls.map jsText).toArray)).toArray",executions.map(cs=>cs.map(b=>q(b))));
  const parsed=[];
  for(const b of asm.filter(b=>b.type==="tool-call")){
    try{parsed.push([b.arguments,JSON.parse(b.arguments)]);}catch(error){assert.ok(error instanceof SyntaxError);}
  }
  const prep=head+"Prep",parser=head+"Parse";
  defs.push("private def "+parser+" (k : String) := (["+parsed.map(([k,v])=>"("+q(k)+","+lean(v)+")").join(",")+
    "] : List (String × Value)).lookup k");
  defs.push("private def "+prep+" := BatchAdmission.inputOf "+parser+" (Value.obj []) Value.str (some 1) none 0");
  const view="fun (x : BatchAdmission.PreparedInput Value) => #[x.callId,x.name,jsText x.args]";
  check.observe("(("+sentBatch+".getD []).map (fun b => ("+view+") ("+prep+" (inputBlock b)))).toArray",prepared.map(([id,n,v])=>[id,n,q(v)]));
  const policy=head+"Policy";
  defs.push("private def "+policy+" (input : BatchAdmission.PreparedInput Value) : Decision := ⟨"+
    "(if (input.args.get \"permit\").scalarEq (.bool false) then \"deny\" else \"allow\"),"+
    "⟨true,true,\"ask\",false,false,false,\"\"⟩,⟨true,false,false,false,false,false,true,false,true⟩⟩");
  const admitted="fun i => (atBody (ExecutorEntry.stock \"native\" 2 3 4) [1,2] cs i "+prep+" "+policy+").map Prod.snd";
  if(!web)check.observe("(let cs := "+sentBatch+".getD []; (((List.range cs.length).filterMap ("+admitted+")).map ("+view+")).toArray)",
    bodies.map(([id,n,v])=>[id,n,q(v)]));
  if(web){
    const subscribers=head+"Subs",pending=head+"Pending";
    const entries=[];
    for(const [i,role] of ["owner","owner","member"].entries()){
      const clientId="client-"+i,owner=role==="owner"?0:2;
      const used=entries.map((_,j)=>q("client-"+j)).join(",");
      const opened='EventFeed.subscribe (some '+owner+') (fun _ => true) (fun _ => "answer") (fun _ => '+q(role)+
        ') (Lean.Json.mkObj [("args",Lean.Json.mkObj [])]) true ['+used+'] ['+q(clientId)+']';
      entries.push("("+opened+").map (fun c => ("+i+",c))");
    }
    defs.push("private def "+subscribers+" : List (Nat × EventFeed.Client) := ["+entries.join(",")+"].reduceOption");
    check.observe("("+subscribers+'.map (fun (_,c) => #[c.id,toString c.peer,toString c.answers])).toArray',
      web.clients.map(c=>[c.id,c.peer.principal.kind==="owner"?"0":"2",String(c.answers)]));
    defs.push("private def "+pending+" := initialDeliveries "+subscribers);
    assert.equal(web.receipts.length,options.replies.length);
    assert.equal(records.filter(e=>e.type==="approval/asked").length,options.replies.length);
    const audits=records.filter(e=>e.type==="approval/decided");
    assert.equal(audits.length,options.replies.length);
    for(const [i,{key,xs,delivered,history,snapshots}] of web.receipts.entries()){
      assert.equal(history.length,options.replies[i].length);
      check.observe("("+pending+".getD []).toArray",delivered);
      const submission=s=>"⟨"+[q(s.clientId),q(s.key),s.peer,q(s.kind),q(s.interactions),s.aborted,
        s.answer==="next"?".next":".result "+q(s.answer)].join(",")+"⟩";
      const replies="["+xs.map(submission).join(",")+"]";
      function change(op){
        if(op.tag==="reply")return ".reply "+submission(op.value);
        if(op.tag==="close")return ".disconnect "+op.object;
        if(op.tag==="cancel")return ".cancel";
        assert.equal(op.tag,"open");
        return '.connect ⟨some '+op.peer+',true,"answer",'+q(op.peer===2?"member":"owner")+
          ',Lean.Json.mkObj [("args",Lean.Json.mkObj [])],true,['+op.draws.map(q).join(",")+']⟩';
      }
      const changes=head+"Changes"+i,initial=head+"Initial"+i;
      defs.push("private def "+changes+" : List DshLiveApproval.Change := ["+history.map(change).join(",")+"]",
        "private def "+initial+" := DshLiveApproval.initial "+subscribers);
      for(const [n,snapshot] of snapshots.entries()){
        const state="(DshLiveApproval.afterChanges "+q(key)+" "+initial+" ("+changes+".take "+n+"))";
        check.observe("("+state+".clients.map Prod.fst).toArray",snapshot.active);
        check.observe("("+state+".deliveries.toList.map List.toArray).toArray",snapshot.pending===null?[]:[snapshot.pending]);
      }
      const ticket=head+"Ticket"+i,guarded=prepared[i][0]===options.guardID;
      const setup=config+" "+inputs+" "+Boolean(cancel)+" "+!(options.appendFails||options.endFails)+
        " "+!options.limitFails+" "+q(key)+" "+subscribers+" ";
      const slot=' (ExecutorEntry.stock "native" 2 3 4) [1,2] '+i+" "+prep+
        ' ⟨true,true,"ask",false,false,false,""⟩ ⟨true,false,'+guarded+',false,false,false,true,false,true⟩';
      defs.push("private def "+ticket+" := DshLiveApproval.sdkEntries "+setup+changes+slot);
      if(xs.length===history.length){
        check.observe("("+ticket+".map (fun x => ("+view+") x.2)) == ((sdkWebAsk "+setup+replies+slot+").map (fun x => ("+view+") x.2))",true);
      }
      const cid=prepared[i][0];
      check.observe("("+ticket+".map (fun x => ("+view+") x.2)).toArray",checkpoint.checks.filter(v=>v.id===cid).map(v=>[v.id,v.name,q(v.args)]));
      const visit=checkpoint.checks.find(v=>v.id===cid);
      if(visit){
        const rows=visit.rows;
        const auditId=audits[i].data.id;
        const ask=rows.findIndex(e=>e.type==="approval/asked" && e.data.id===auditId);
        const decision=rows.findIndex(e=>e.type==="approval/decided" && e.data.id===auditId);
        assert.ok(visit.before<=ask && ask<decision);
        assert.equal(rows[ask].data.callId,cid);
        assert.equal(rows[ask].data.toolName,prepared[i][1]);
        const json=v=>"((Lean.Json.parse "+q(JSON.stringify(v))+").toOption.getD .null)";
        const array=rows=>"["+rows.map(json).join(",")+"]";
        const publications=rows=>rows.map(v=>".publish "+json(v));
        const actions=publications(rows.slice(decision+1));
        if(!options.noWriter)actions.push(".beginWrite",".finishWrite "+(visit.before>0)+" (fun _ => .ok)");
        const window=head+"Window"+i;
        defs.push("private def "+window+" : DshLiveApproval.AuditWindow := { writer := { ack := "+array(visit.synced.slice(0,visit.before))+", buffered := "+array(options.noWriter?[]:rows.slice(visit.before,ask))+
          " }, log := "+array(rows.slice(0,ask))+", between := ["+publications(rows.slice(ask+1,decision)).join(",")+
          "], afterDecision := ["+actions.join(",")+"], auditId := "+q(auditId)+', reason := some "fixture", askedTime := '+
          json(rows[ask].time)+", decidedTime := "+json(rows[decision].time)+", openTurn := true, askedOK := true, decidedOK := true, "+
          "listeners := [.jsonl true .ok .ok"+(options.failListener?", .other .failed":"")+"], live := true, abortedAtCheckpoint := false }");
        const qst=' ⟨true,true,"ask",false,false,false,""⟩ ⟨true,false,false,false,false,false,true,false,true⟩';
        const routing=head+"Route"+i,sid=q(id),store=head+"Store"+i;
        defs.push("private def "+store+" : SessionRegistry.Registry := "+
          "(SessionRegistry.enter ⟨fun _ => none,fun _ => none⟩ ⟨0,"+sid+",[]⟩ 0).getD ⟨fun _ => none,fun _ => none⟩",
          "private def "+routing+" : SdkJournal.Routing := "+
          "{ sessions := "+store+", session := ⟨0,"+sid+",[]⟩, backend := fun _ => .free, prior := "+
          (options.noWriter?"[.registry "+sid+" .claim]":"WriterPublication.changes .factory "+sid+
            " 0 (WriterPublication.completed .factory .free 9)")+", states := fun _ => "+window+
          ".writer, other := "+(options.failListener?"[.failed]":"[]")+", drain := .ok, handleFlush := .ok }");
        check.observe("SdkJournal.live "+store+" ⟨1,"+sid+",[]⟩",false);
        check.observe("((SdkJournal.handle "+routing+").toList.toArray : Array Nat)",options.noWriter?[]:[0]);
        check.observe("((DshLiveApproval.checkpointEntries (SdkJournal.window "+routing+" "+window+")"+qst+" "+ticket+
          ").map (fun x => ("+view+") x.2)).toArray",
          bodies.filter(([id])=>id===cid).map(([id,n,v])=>[id,n,q(v)]));
        check.observe("("+ticket+".map (fun x => SdkJournal.acknowledged "+routing+" "+window+" x.2"+qst+")) == ["+
          array(visit.synced.slice(visit.before))+"]",true);
        if(visit.synced.length){
          const recovered="("+ticket+".map (fun x => "+window+".writer.ack ++ SdkJournal.acknowledged "+routing+" "+window+" x.2"+qst+"))";
          for(const index of [ask,decision]){
            check.observe("("+recovered+".map (fun rs => rs["+index+"]?)) == [some "+json(visit.synced[index])+"]",true);
          }
        }
        assert.equal(Boolean(visit.passed),bodies.some(([id])=>id===cid));
      }
      assert.equal(audits[i].data.id,"audit-"+(i+1));
      assert.equal(audits[i].data.outcome,options.outcomes[i]);
    }
  }
  if(!event)return;
  check.observe(ev+".isSome",actualMessage);
  check.observe("(("+ev+".map (fun p => (p.1.map jsText,jsText p.2))) == ("+head+"Event.map (fun p => (p.1.map jsText,jsText p.2))))",true);
  const cold=await reopen(h,current.snapshotEvents());
  const finishRow=cold.eventAt(event.seq).data.stream.find(r=>r.type==="chunk"&&r.chunk.type==="finish");
  const logged=finishRow?.chunk.replayState;
  assert.deepEqual(logged,finish?.replayState);
  check.observe("(if "+c+" then jsText (envelope (header "+head+"Msg (requestedModel "+head+"Msg "+opt(requested)+") "+request+".digest) (marks "+head+"Msg)) else "+q("null")+")",q(logged??null));
  if(actualMessage){
    const committed=event.data.message,meta=committed.source.replayState;
    check.observe(checkBody("("+head+"Event.map Prod.fst).getD []")+" == "+JSON.stringify(committed.content.map(x=>q(x))),true);
    check.observe("jsText "+raw,q(meta??null));
    const recovered=cold.deriveMessages().filter(m=>m.role==="assistant");
    if(committed.content.length){
      assert.equal(recovered.length,1);
      const table=new Map(),notices=[],saved=recovered[0],sdk=toPiAssistant(saved,s=>notices.push(s),table);
      const d=table.get(sdk);
      const parse="(fun k => ("+parser+" k).getD Value.undef)", str='(fun v => stringVal v)';
      const row="("+ev+".getD ([],Value.undef))";
      const post="(run "+str+" "+parse+" "+lean({provider:sourceProvider,model:sourceModel})+" "+row+".1 "+row+".2)";
      check.observe("("+post+".digest == "+opt(d)+")",true);
      check.observe(post+".diagnostic",notices.length>0);
      for(const [i,nextSystem,manual] of [[0,system,false],[1,system+" edited",false],[2,system+" edited",true]]){
        const nextHash=head+"NextHash"+i, handoff=head+"Hand"+i;
        const tail={role:"toolResult",content:[]};
        hashes.clear();
        const next=bindThinkingToPrefix({systemPrompt:nextSystem,messages:[ctx.messages[0],sdk,tail]},route,table,manual,()=>{});
        // The assistant decision reads the two preceding hashes. Its own hash and
        // the final tool result are outside the observed SDK-message position.
        digestTable(nextHash,[...hashes].slice(0,2));
        defs.push("private def "+handoff+" := bindPrefix "+nextHash+" (record (fun _ => none) 1 "+post+".digest) "+q(route)+" "+manual+" "+
          lean({systemPrompt:nextSystem})+" [⟨0,"+lean(ctx.messages[0])+"⟩,⟨1,"+post+".message.getD .undef⟩,⟨2,"+lean(tail)+"⟩]");
        check.observe("("+handoff+".sent[1]?.map jsText == some "+q(q(next.context.messages[1]))+")",true);
      }
      restored++;
    }else assert.deepEqual(recovered,[]);
    assert.equal(meta!==undefined,count&&finish?.replayState!==undefined);
  }
}
async function main(){
  const pair=[{...tool,name:"same",arguments:{permit:false,n:1}},text,
    {...tool,id:"id-2",name:"same",arguments:{permit:true,n:2,nested:[null,"ok"]}}];
  const first=[[0,"self","next"],[1,"self","allowed-once"],[1,"self","allowed-once"]];
  const second=[[1,"event-1","allowed-once"],[1,"self","rejected"],[0,"self","allowed-once"]];
  const fallthrough=[[0,"self","next"],[0,"self","allowed-once"],[1,"self","next"]];
  const ownerOnly=[[0,"self","allowed-once","expired"],[2,"self","allowed-once"],[0,"self","allowed-once","closed"],[0,"self","allowed-once","observe"],[1,"self","allowed-once","another"],[0,"self","allowed-once"]];
  const close=object=>({tag:"close",object}),open=(peer,...draws)=>({tag:"open",peer,draws});
  const reconnect=[close(0),close(1),open(2,"client-0"),close(3),open(3,"client-2","client-0"),
    [0,"self","allowed-once"],[4,"self","allowed-once"],close(4),open(0,"client-0"),[5,"self","allowed-once"]];
  const afterNext=[[0,"self","next"],close(1),open(3,"client-1"),[3,"self","allowed-once"]];
  const afterLastNext=[close(1),[0,"self","next"],open(3,"client-1"),[3,"self","allowed-once"]];
  const afterCancel=[close(0),{tag:"cancel"},open(3,"client-0"),[3,"self","allowed-once"]];
  for(const options of [{bs:[tool],replies:[reconnect],outcomes:["allowed-once"]},
    {bs:[tool],replies:[reconnect],failListener:true,outcomes:["allowed-once"]},
    {bs:[tool],replies:[reconnect],noWriter:true,outcomes:["allowed-once"]},
    {bs:pair,reuseID:true,replies:[first,first],outcomes:["allowed-once","allowed-once"]},
    {bs:[tool],replies:[afterNext],outcomes:["allowed-once"]},
    {bs:[tool],replies:[afterLastNext],outcomes:["unavailable"]},{bs:[tool],replies:[afterCancel],outcomes:["unavailable"]},
    {bs:pair,reuseID:true,guardID:"id-2",replies:[ownerOnly,first],outcomes:["allowed-once","allowed-once"]},
    {bs:pair,replies:[first,second],outcomes:["allowed-once","rejected"]},
    {bs:pair,replies:[fallthrough,[[0,"self","allowed-once"]]],outcomes:["unavailable","allowed-once"]},
    {bs:pair,extraClose:true},{bs:pair,endFails:true},{bs:[tool],openRaw:""},{bs:[tool],openRaw:"unfinished"},{bs:[tool],openRaw:' {"permit": false} '},{bs:pair},{bs:[...pair].reverse()},{bs:pair,limitFails:true},{bs:pair,appendFails:true},{},{stop:"length"},{bs:[tool],stop:"length"},{bs:[text],final:[]},{bs:[text],final:[think]},
    {bs:[text],stop:"stop",sourceModel:"other"},{route:"openai-responses"},{system:"changed"},
    {bad:true},{bad:true,stop:"length"},{bs:[tool,tool]},{bs:[tool,tool],stop:"length"},
    {terminal:"error",stop:"aborted"},{terminal:"eof"},{stop:"pending"},{cancel:"before"},
    {cancel:"after"},{cancel:"after",bs:[think,text],stop:"stop"},{cancel:"after",bs:[tool]},
    {bs:[{...text,text:"   "}],cancel:"before"},{bs:[],stop:"stop"},{bs:[],stop:"length"},
    {requested:undefined,sourceModel:"upstream-model",minimal:true,bs:[think],stop:"stop"},
    {bs:[text,tool,think],cancel:"after",stop:"length"},
    {bs:[{...text,text:" "},think],cancel:"after",stop:"stop"},
    {bs:[text,{...text,text:"second"}],final:[{...text,textSignature:"first"},text],stop:"stop"}])await observe(options);
  console.log(histories+" real step runs, "+messages+" message events, "+attempts+" attempt events, "+restored+" restored messages, "+(messages+attempts)+" post-step disk reopens, "+checkpointReads+" pre-body checkpoint disk reads, "+check.write()+" observations");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
