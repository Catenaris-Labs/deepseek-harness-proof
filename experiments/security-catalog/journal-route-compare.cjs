// Execute the installed tracker callbacks and the real handle's queue/drain.
// Only timer delivery and the persistContiguous storage boundary are controlled.
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,root);
const {literal:q,oracle} = require("./oracle.cjs");
const src = file("session/session-persistence-jsonl/src/storage.ts");
const types = ["JsonlBackendTracker","JsonlSessionHandle"];
class AlreadyOwned extends Error {}
class ClosedHandle extends Error {}
const {JsonlBackendTracker,JsonlSessionHandle} = load(declarations(src,types),"({"+types.join(",")+"})",{
  SessionHandleClosedError:ClosedHandle,SessionAlreadyOwnedError:AlreadyOwned, SessionAlreadyExistsError:AlreadyOwned, brandString:x=>x,
  LIVE_WRITE_BATCH_MAX_DELAY_MS:1,setTimeout:()=>1,clearTimeout:()=>{},
  materializeAppendBatch:structuredClone,
  assertContiguous:(_sid,rows,cursor)=>rows.forEach((row,i)=>assert.equal(row.seq,cursor+i))
});
const defs=["open JournalRoute Checkpoint AuditQueue","private def emptyTable : Table := fun _ => .free",
  "private def emptyStates : Nat → State Nat := fun _ => {}",
  "private def failedWrite (s : String) : Status := if s = \"write\" then .failed else .ok"];
const audit=oracle(out,"JournalRouteObservations","JournalRoute",defs);
const list=xs=>"["+xs.join(",")+"]";
async function scenario(index,kind) {
  const hooks=new Map(), handles=[], sent=[], writes=[], flushed=[], seen=[];
  const tracker=new JsonlBackendTracker("fixture");
  tracker.install({effect:fn=>{[...fn()];return ()=>{};},on:(k,f)=>{hooks.set(k,f);return ()=>{};}});
  const session="a", foreign="b", before=[], during=[];
  let log=before, waiting, resume;
  const held=new Promise(r=>{waiting=r;});
  const released=new Promise(r=>{resume=r;});
  function reg(sid,op) {log.push(".registry "+q(sid)+" ("+op+")");}
  function claim(sid,create=false) {
    reg(sid,create?".create":".claim");
    const occupied=tracker.writers.has(sid);
    const call=()=>create?tracker.registerCreated({id:sid},0):tracker.claimWrite(sid);
    if(occupied)assert.throws(call,AlreadyOwned);else call();
  }
  function rollback(sid){reg(sid,".rollback");tracker.releaseClaim(sid);}
  function open(sid,access="write") {
    const h=handles.length;
    const writer=new JsonlSessionHandle({},sid,{id:sid},access,{materialized:true});
    handles.push(writer);writes[h]=[];sent[h]=[];
    const enqueue=writer.enqueueLive.bind(writer);
    writer.enqueueLive=(e,report)=>{sent[h].push(e.data);return enqueue(e,report);};
    const flush=writer.flush.bind(writer);
    writer.flush=()=>{flushed.push(h);return flush();};
    writer.persistContiguous=async batch=>{
      log.push(".beginWrite "+h);
      if(kind==="during" || kind==="failed"){waiting();await released;}
      const fail=kind==="failed";
      log.push(".finishWrite "+h+" true "+(fail?"failedWrite":"(fun _ => .ok)"));
      if(fail)throw Error("fixture disk");
      writes[h].push(...batch.map(x=>x.data));
    };
    reg(sid,".adopt "+q(access)+" "+h);
    assert.equal(tracker.adopt(writer),writer);
    return h;
  }
  function release(h){
    const w=handles[h];reg(w.id,".release "+q(w.access));tracker.release(w,true);
  }
  function pub(sid,n){
    log.push(".publish "+q(sid)+" "+n);
    hooks.get("session/event")({id:sid},{seq:log.length,type:"fixture",data:n});
  }
  function snapshot(sid){
    const value=tracker.writers.get(sid);
    const slot=value===undefined?".free":value===null?".claimed":"(.writing "+handles.indexOf(value)+")";
    seen.push({n:before.length,sid,slot});
  }
  pub(session,0);snapshot(session);claim(session,true);claim(session);snapshot(session);
  const read=open(session,"read");release(read);snapshot(session);
  claim(foreign);open(foreign);pub(foreign,99);snapshot(foreign);
  if(kind!=="reserved")rollback(session);
  let a;
  if(!["missing","reserved"].includes(kind)){
    claim(session);a=open(session);
    pub(session,7);pub(session,7);claim(session,true);snapshot(session);
    if(kind==="before"){release(a);claim(session);a=open(session);pub(session,8);}
  }
  snapshot(session);
  const captured=tracker.writers.get(session);
  const result=hooks.get("session/flush")({id:session});
  assert.equal(result===undefined,captured==null);
  log=during;
  const done=Promise.resolve(result).then(()=>true,e=>{assert.equal(e.message,"fixture disk");return false;});
  if(kind==="during" || kind==="failed"){
    await Promise.race([held,done.then(()=>{throw Error("drain finished before fixture barrier");})]);
    if(kind==="during"){
      pub(session,9);release(a);claim(session);open(session);pub(session,10);
    }
    pub(foreign,100);resume();
  }
  const passed=await done;
  const pre="routeBefore"+index,tail="routeDuring"+index;
  defs.push("private def "+pre+" : List (Event Nat) := "+list(before),
    "private def "+tail+" : List (Event Nat) := "+list(during));
  for(const {n,sid,slot} of seen)
    audit.observe("tableAfter emptyTable ("+pre+".take "+n+") "+q(sid)+" == "+slot,true);
  const hs=captured==null?[]:[handles.indexOf(captured)];
  audit.observe("(selected (tableAfter emptyTable "+pre+" "+q(session)+")).toList.toArray",hs);
  audit.observe("gate emptyStates emptyTable "+q(session)+" "+pre+" "+tail+" [] "+
    (kind==="failed"?".failed":".ok")+" .ok true false",passed);
  assert.deepEqual(flushed,passed?hs:[]);
  for(let h=0;h<handles.length;h++){
    const history="("+pre+" ++ "+tail+")";
    audit.observe("(publications "+h+" emptyTable "+history+").toArray",sent[h]);
    audit.observe("((receipts (emptyStates "+h+") (diskTrace "+h+" emptyTable "+history+")).flatMap Receipt.rows).toArray",writes[h]);
  }
}
// Exercise create/open/close through JsonlSessionPersistence. The modeled
// disk acknowledgements correspond to the fixture's resolved persistBatch.
async function publicClose() {
  const {methods}=require("./source-fixture.cjs")(compiler,root);
  const srcService=file("session/session-persistence-jsonl/src/index.ts");
  const policy=file("session/session-checkpoint-policy/src/index.ts");
  const install=load(declarations(policy,["apply","afterCheckpoint","abortedBeforeDispatchResult"]),"apply");
  const Service=methods(srcService,["open","create","releaseHandle"],{
    JsonlSessionHandle,SessionAlreadyExistsError:AlreadyOwned,materializeCreateHeader:structuredClone,
    toHeaderLine:()=>{},SessionLogOffset:x=>x,dirname:require("node:path").dirname
  });
  const tracker=new JsonlBackendTracker("fixture"),svc=new Service(),hooks=new Map();
  const rows=[],header={id:"a",cwd:"/fixture",createdAt:1},session={id:header.id};
  const ctx={on:(k,f)=>{hooks.set(k,f);return ()=>{};},effect:fn=>{[...fn()];return ()=>{};},
    sessions:{flush:s=>hooks.get("session/flush")(s)}};
  tracker.install(ctx);install(ctx);
  let pause,resume;
  const paused=new Promise(r=>{pause=r;}),go=new Promise(r=>{resume=r;});
  const lease=()=>({release:async()=>{}});
  Object.assign(svc,{tracker,ensureRootEncoding:async()=>{},acquireWriteLease:lease,acquireLease:lease,
    findLog:async()=>rows.length?{currentPath:"/fixture/log"}:undefined,
    requireStoredLog:async()=>({meta:header,events:rows,inheritedEventCount:0}),
    persistBatch:async(h,batch)=>{pause();await go;rows.push(...batch);tracker.materialized(h.id);}});
  const creator=await svc.create(header),reader=await svc.open("a","read");
  assert.equal(tracker.writers.get("a"),creator);
  await reader.close();
  function publish(data){hooks.get("session/event")(session,{seq:rows.length,time:1,type:"fixture",data});}
  publish(41);
  const exec={agent:{session},signal:new AbortController().signal};
  let entered=0;
  const dispatch=()=>hooks.get("tools/execute")(exec,()=>{entered++;});
  const pending=dispatch();
  await Promise.race([paused,pending.then(()=>{throw Error("expected a pending write");})]);
  const closing=creator.close();
  await assert.rejects(svc.open("a","write"),AlreadyOwned);
  assert.equal(tracker.writers.get("a"),creator);
  resume();
  await assert.rejects(pending,ClosedHandle);await closing;
  assert.equal(entered,0);
  defs.push('private def publicBefore : List (Event Nat) := [.registry "a" .create, .registry "a" (.adopt "write" 0), .registry "a" (.adopt "read" 1), .registry "a" (.release "read"), .publish "a" 41]',
    'private def publicDuring : List (Event Nat) := [.beginWrite 0, .registry "a" .claim, .finishWrite 0 false (fun _ => .ok)]');
  audit.observe('gate emptyStates emptyTable "a" publicBefore publicDuring [] .ok .failed true false',entered===1);
  audit.observe('((receipts (emptyStates 0) (diskTrace 0 emptyTable (publicBefore ++ publicDuring))).flatMap Receipt.rows).toArray',rows.map(e=>e.data));
  audit.observe('writer (tableAfter emptyTable (publicBefore ++ publicDuring ++ [.registry "a" (.release "write")]) "a") == none',!tracker.writers.has("a"));
  const reopened=await svc.open("a","write");
  publish(42);await dispatch();
  assert.equal(entered,1);assert.equal(tracker.writers.get("a"),reopened);
  defs.push('private def reopenedBefore : List (Event Nat) := publicBefore ++ publicDuring ++ [.registry "a" (.release "write"),.registry "a" .claim,.registry "a" (.adopt "write" 2),.publish "a" 42]',
    'private def reopenedDrain : List (Event Nat) := [.beginWrite 2,.finishWrite 2 true (fun _ => .ok)]');
  audit.observe('gate emptyStates emptyTable "a" reopenedBefore reopenedDrain [] .ok .ok true false',entered===1);
  for(const [token,observed] of [[0,rows.slice(0,1)],[2,rows.slice(1)]])
    audit.observe('((receipts (emptyStates '+token+') (diskTrace '+token+' emptyTable (reopenedBefore ++ reopenedDrain))).flatMap Receipt.rows).toArray',observed.map(e=>e.data));
  await reopened.close();
}

(async()=>{
  await publicClose();
  const cases=["missing","reserved","same","before","during","failed"];
  for(const [i,kind] of cases.entries())await scenario(i,kind);
  console.log("JSONL writer registration and checkpoint: "+audit.write()+" source comparisons");
})().catch(e=>{console.error(e);process.exitCode=1;});
