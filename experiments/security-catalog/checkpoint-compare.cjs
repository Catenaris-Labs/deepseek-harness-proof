// Checkpoint scenarios schedule in-memory filesystem promises. The parent
// notice scenarios additionally round-trip temporary JSONL files.
const assert = require("node:assert/strict");
const path = require("node:path").posix;
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle} = require("./oracle.cjs");
const checks = oracle(out,"CheckpointObservations","Checkpoint",["open Checkpoint"]);
const checkpoint = file("session/session-checkpoint-policy/src/index.ts");
const sessionCode = file("core/session/src/index.ts");
const storage = file("session/session-persistence-jsonl/src/storage.ts");
const disk = file("session/session-persistence-jsonl/src/index.ts");
const pipeline = file("core/tools/src/pipeline.ts");
const values = file("session/session-persistence/src/storage-contract.ts");
const names = (tree,ids,env={}) => load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
const installPolicy = names(checkpoint,["apply","afterCheckpoint","abortedBeforeDispatchResult"],
  {TOOL_ABORTED_BEFORE_DISPATCH:"aborted"}).apply;
const callbacks = names(sessionCode,["collectSessionCallbacks","invokeContainedSessionObservers"]);
const Session = methods(sessionCode,["commit"],callbacks);
const Tracker = methods(storage,["install","claimWrite","adopt"]);
const Batch = methods(file("core/tools/src/batch.ts"),["start"]);
const Writer = methods(storage,["enqueueLive","drainLive","drainBuffered","enqueueChain","persistContiguous","flush","run","assertOpen"],{
  ...names(values,["assertContiguous","materializeAppendBatch"],{snapshotJsonValue:structuredClone}),
  setTimeout:()=>({}),clearTimeout:()=>{},LIVE_WRITE_BATCH_MAX_DELAY_MS:1
});
const Native = methods(pipeline,["dispatchToolBody"],{
  ...names(pipeline,["isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult"],{
    TOOL_ABORTED_BEFORE_DISPATCH:"aborted",toolErrorResult:()=>({content:[],isError:true})})
});
const entryMethods = ["persistBatch","materialize","materializePosix","appendLines","writeSyncedTempFile","syncDirPosix","rollbackAppend"];
const status = v => "(Status."+v+")";
const joined=require("./approval-checkpoint-compare.cjs")(compiler,dsh,out);
const prompts=require("./prompt-checkpoint-compare.cjs")(compiler,dsh,out);
const notices=require("./notice-journal-compare.cjs")(compiler,dsh,out);
let visits=0;
async function scenario(c) {
  const ops=[],hooks=new Map(),writes=[],events=[],controller=new AbortController();
  const root="/fixture/db",project=root+"/project",dir=project+"/session",final=dir+"/log";
  const dirs = new Map([[path.dirname(root),"root-parent-sync"],[root,"root-sync"],[project,"project-sync"],[dir,"session-dir-sync"]]);
  let reached,release;
  const atHold = new Promise(r=>{reached=r;});
  async function record(op) {
    ops.push(op);
    if(c.hold === op) {
      reached();
      await new Promise(r=>{release=r;});
    }
    if(c.fail === op) throw Error("fixture "+op);
  }
  const Disk = methods(disk,entryMethods,{
    projectDir:()=>project,sessionDir:()=>dir,logPath:()=>final,dirname:path.dirname,
    randomBytes:()=>({toString:()=>"fixture"}),mkdir:async()=>{},rm:async()=>{},
    link:async()=>record("link"),open:async(p,mode)=>({
      stat:async()=>({size:0}),close:async()=>{},truncate:async()=>{},
      writeFile:async content=>{await record("write");writes.push(content);},
      sync:async()=>{if(mode!=="r+")await record(mode==="r"?dirs.get(p):"file-sync");}
    })
  });
  const ioDisk=Object.assign(new Disk(),{root,coldLogMemo:new Map(),tracker:{materialized(){}},
    ensureRootEncoding:async()=>{},rejectOppositeArtifact:async()=>{},rejectExistingLog:async()=>{},
    encodeMaterialization:async(_m,_n,rows)=>rows,encodeEventBatch:async rows=>rows});
  const attachments=new WeakMap();
  const Store=methods(sessionCode,["liveEntryFor","flush"],{attachments,...callbacks});
  const store=new Store();
  const ctx={sessions:store,on:(name,fn)=>{hooks.set(name,[...(hooks.get(name)||[]),fn]);return ()=>{};},
    logger:{warn:()=>{}},effect:generator=>{[...generator()];return ()=>{};},
    events:{dispatch:(_mode,[,name])=>hooks.get(name)||[]}};
  const sid=c.notice?"parent":"s";
  const s=Object.assign(new Session(),{id:sid,log:[],surfaceManager:{validateNext(){}}});
  const entry={id:sid,session:s,carrier:{},emitCtx:ctx};
  attachments.set(s,entry); store.store=new Map(c.live?[[sid,entry]]:[]); store.ctx=ctx;
  store.get=id=>store.store.get(id)?.session;
  s.append=(type,data)=>{const row={type,data,seq:s.log.length,time:1};s.commit(row,entry);return row;};
  const writer=Object.assign(new Writer(),{id:sid,state:{cursor:0,materialized:c.existing},header:{id:sid,cwd:"/fixture"},
    chain:Promise.resolve(),buffered:[],storage:ioDisk,access:"write",ensureLease:async()=>{}});
  if(c.backend){
    const tracker=Object.assign(new Tracker(),{writers:new Map(),openHandles:new Set(),name:"fixture"});
    tracker.claimWrite(s.id);
    if(c.owned)assert.equal(tracker.adopt(writer),writer);
    tracker.install(ctx);
  }
  if(c.otherFail)ctx.on("session/flush",()=>{throw Error("fixture listener");});
  installPolicy(ctx);
  if(c.notice)return notices.run(c,s,store,writer);
  if(c.prompt)return prompts.run({c,session:s,store,writer,writes,ops,atHold,releaseHold:()=>release()});
  const seq=new Batch();
  seq.input={agent:{session:s},log:{turn:0,step:0}};
  seq.start({name:"fixture",id:"call",arguments:"{}"});
  const exec={name:"fixture",callId:"call",arguments:{},agent:c.agent?{session:s}:undefined,
    parent:c.nested?{}:undefined,signal:controller.signal};
  if(c.approval) return joined.run({c,session:s,store,writer,writes,ops,exec,hooks,atHold,releaseHold:()=>release()});
  const slot=new Native();
  slot.cancellationStates=new WeakMap([[exec,{callerSignal:controller.signal,bodyInvoked:false}]]);
  const body=()=>{events.push(writer.state.cursor);return {content:[]};};
  slot.resolveExecution=()=>({execute:body}); slot.createSuccessResult=(_e,_t,v)=>v;
  if(c.abort) controller.abort();
  const next=()=>slot.dispatchToolBody(exec);
  let flushResult="unused";
  const realFlush=store.flush.bind(store);
  store.flush=async session=>{
    flushResult="waiting";
    try {const v=await realFlush(session);flushResult="ok";return v;}
    catch(e){flushResult="failed";throw e;}
  };
  let downstream=0;
  const hook=(name)=>hooks.get(name)[0];
  const tool=()=>hook("tools/execute")(exec,()=>{downstream++;return next();});
  const model=async()=>{const stream=hook("llm/stream")(c.noSession?{}:{sessionId:"s"},async function*(){downstream++;yield "chunk";});
    for await(const chunk of stream)assert.equal(chunk,"chunk");};
  const pre=()=>hook("agent/pre-step")({agent:{session:s}},async()=>{downstream++;return "go";});
  let thrown;
  const go=(c.mode==="model"?model:c.mode==="step"?pre:tool)().then(()=>true,e=>{thrown=e;return false;});
  const plan="fsPlan "+c.existing;
  const asksFlush=c.mode==="tool" ? (c.agent && !c.nested) : c.mode==="step" || (!c.noSession && c.live);
  const hasIO=asksFlush && c.live && c.backend && c.owned;
  const listeners=(d)=>"["+(c.backend?["(.jsonl "+c.owned+" "+status(d)+" .ok)"]:[]).concat(c.otherFail?["(.other .failed)"]:[]).join(",")+"]";
  function inspect(blocked) {
    const outcome=blocked?"waiting":c.fail?"failed":"ok";
    const point=blocked?c.hold:c.fail;
    const fn=point?"(fun x => if x = "+literal(point)+" then "+status(outcome)+" else .ok)":"(fun _ => Status.ok)";
    if(hasIO){
      checks.observe("((io "+fn+" ("+plan+")).1).toArray",ops);
      const batch="([.publish 0,.beginWrite,.finishWrite "+c.existing+" "+fn+"] : List (DiskAction Nat))";
      checks.observe("((receipts {} "+batch+").flatMap Receipt.rows).toArray",Array.from({length:writer.state.cursor},(_,i)=>i));
      checks.observe("((("+batch+".flatMap lowerDisk).foldl AuditQueue.step {}).buffered).toArray",writer.buffered.map(e=>e.seq));
    }
    else assert.deepEqual(ops,[]);
    if(hasIO && !blocked && !c.fail)assert.ok(writes[0]?.[0]?.type === "tool/call",JSON.stringify(c)+" "+(thrown?.stack||"no write"));
    const queue="({buffered := "+(hasIO && outcome!=="ok"?"[0]":"[]")+"} : AuditQueue.State Nat)";
    const f="(flush "+c.live+" "+queue+" "+listeners(hasIO?outcome:"ok")+")";
    if(asksFlush)checks.observe("("+f+" == "+status(flushResult)+")",true);
    else assert.equal(flushResult,"unused");
    const expected=c.mode==="tool"?"toolNext "+c.agent+" "+c.nested+" "+c.abort+" "+f:
      c.mode==="model"?"modelNext "+(!c.noSession)+" "+c.live+" "+f:"("+f+" == .ok)";
    checks.observe(expected,downstream===1);
    if(c.mode==="tool"){
      checks.observe("("+expected+") && "+(!c.abort),events.length===1);
      if(hasIO && events.length)assert.deepEqual(events,[1]);
    }
  }
  if(c.hold){await atHold;inspect(true);release();}
  await go;inspect(false);visits++;
}
(async()=>{
  const base={mode:"tool",agent:true,nested:false,abort:false,existing:true,owned:true,backend:true,live:true};
  for(const mode of ["tool","model","step"]) {
    for(const opts of [{},{existing:false},{fail:"file-sync"},{existing:false,fail:"link"},
        {hold:"file-sync"},{hold:"file-sync",otherFail:true},{owned:false},{backend:false},{live:false},{noSession:true}])
      await scenario({...base,mode,...opts});
  }
  for(const fail of ["root-parent-sync","root-sync","project-sync","write","file-sync","session-dir-sync"])
    await scenario({...base,existing:false,fail});
  for(const opts of [{nested:true},{agent:false},{abort:true},{otherFail:true}]) await scenario({...base,...opts});
  for(const opt of [{},{existing:false},{split:true},{reply:"rejected"},{reject:"approval/asked"},
    {reject:"approval/decided"},{fail:"file-sync"},{existing:false,fail:"session-dir-sync"},
    {hold:"file-sync"},{existing:false,hold:"link"},{otherFail:true}])
    await scenario({...base,approval:true,...opt});
  for (const aborted of [false,true]) {
    for (const opts of [{},{existing:false},{hold:"file-sync"},{existing:false,hold:"session-dir-sync"},
      {fail:"file-sync"},{existing:false,fail:"link"}]) await scenario({...base,prompt:true,aborted,...opts});
  }
  for (const compression of ["none","zstd"]) await scenario({...base,notice:true,existing:false,compression});
  for (const route of [{owned:false},{backend:false}]) await scenario({...base,...route,notice:true,existing:false,compression:"none"});
  console.log("Parent notice journal observations:",notices.write());
  console.log("Parent notice cold-read observations:",notices.writeRecovery());
  console.log("Prompt-to-disk observations:",prompts.write());
  console.log("Approval-to-disk observations:",joined.write());
  console.log("Recorded "+checks.write()+" checkpoint observations across "+visits+" offline dispatches.");
})().catch(e=>{console.error(e);process.exitCode=1;});
