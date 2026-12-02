// Deterministic in-memory persistence, with an explicitly controlled async
// write result. Each snapshot reads the stock handle's queue and cursor.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle}=require("./oracle.cjs");
const observed=oracle(out,"WriterObservations","AuditQueue");
const contract=file("session/session-persistence/src/storage-contract.ts");
const helpers=load(declarations(contract,["assertContiguous","materializeAppendBatch"]),
  "({assertContiguous,materializeAppendBatch})",{snapshotJsonValue:structuredClone});
const Writer=methods(file("session/session-persistence-jsonl/src/storage.ts"),
  ["enqueueLive","drainLive","drainBuffered","enqueueChain","persistContiguous"],{
    ...helpers,setTimeout:()=>({}),clearTimeout:()=>{},LIVE_WRITE_BATCH_MAX_DELAY_MS:1
  });
async function schedule(firstCount,whileBusy,fail) {
  const writer=new Writer(), durable=[], trace=[];
  writer.chain=Promise.resolve(); writer.buffered=[]; writer.state={cursor:0};
  writer.access="write"; writer.ensureLease=async()=>{};
  let announced, complete, inFlight=[];
  function notice(){return new Promise(resolve=>{announced=resolve;});}
  writer.storage={persistBatch:async(_,batch)=>{
    trace.push(".beginWrite"); inFlight=batch.map(e=>e.seq);
    const wait=new Promise((resolve,reject)=>{complete=ok=>ok ? resolve() : reject(Error("fixture write"));});
    announced();
    await wait;
    durable.push(...batch.map(e=>e.seq));
  }};
  function check() {
    assert.equal(writer.state.cursor,durable.length);
    const program="(["+trace.join(",")+"] : List (HarnessSecurity.AuditQueue.Action Nat)).foldl "+
      "HarnessSecurity.AuditQueue.step ({} : HarnessSecurity.AuditQueue.State Nat)";
    observed.observe("let s := "+program+"; #[s.ack.toArray,(s.flight.getD []).toArray,s.buffered.toArray]",
      [durable,inFlight,writer.buffered.map(e=>e.seq)]);
  }
  let seq=0;
  function publish() {
    const event={seq,type:"fixture/audit"};
    trace.push(".publish "+seq++);
    writer.enqueueLive(event,()=>{throw Error("unexpected timer execution");});
  }
  for(let i=0;i<firstCount;i++) publish();
  check();
  const start=notice();
  const drain=writer.drainLive();
  assert.equal(writer.drainLive(),drain);
  await start;
  check();
  for(let i=0;i<whileBusy;i++) publish();
  check();
  const next=notice();
  if(fail) {
    complete(false);
    await assert.rejects(drain,/fixture write/);
    trace.push(".writeFailed"); inFlight=[];
    check();
    const retry=writer.drainLive();
    await next; check();
    complete(true); await retry;
  } else {
    complete(true);
    trace.push(".persisted"); inFlight=[];
    if(whileBusy) {
      await next; check();
      complete(true);
    }
    await drain;
  }
  if(fail || whileBusy) trace.push(".persisted");
  inFlight=[]; check();
}
(async()=>{
  for(const count of [1,3]) for(const concurrent of [0,1,3]) for(const fail of [false,true])
    await schedule(count,concurrent,fail);
  console.log("Recorded "+observed.write()+" JSONL writer observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
