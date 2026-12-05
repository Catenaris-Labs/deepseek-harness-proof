// Exercise the stock Session append routes and the tool settlement methods.
// Only the event bus and the tool outcome are supplied by the driver.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,methods} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle} = require("./oracle.cjs");
const check = oracle(out,"JournalObservations","JournalSeq",["open JournalSeq"]);
const {Session,version,attach,appendPluginRecord,createToolResultMessage}=require("./journal-session.cjs")(compiler,dsh);
const Settlement = methods(file("core/tools/src/batch.ts"),["start","commit"],{createToolResultMessage});
const header = {id:"session",version,createdAt:0,cwd:"/fixture",isSeeded:false};
const nums = xs => "["+xs.join(",")+"]";
for (const seqs of [[],[0],[0,1,2],[0,1,2,3,4],[1],[0,0],[0,2],[1,2,3]]) {
  const seed = seqs.map((seq,i)=>({type:i === seqs.length-1 ? "session/end-seed" : "session/title",seq,time:0,data:i === seqs.length-1 ? {} : {title:"fixture"}}));
  let session;
  try {session=Session.fromRestore("session",seed,header,0,"detached");}
  catch (error) {assert.match(String(error),/seed must be contiguous/);}
  check.observe("seedOK 0 "+nums(seqs), !!session);
  if (!session) continue;
  const writes = seqs.length === 0 ? [".single"] : []; // constructor's resume marker
  const compare = () => check.observe("(run "+nums(seqs)+" ["+writes.join(",")+"]).toArray",session.snapshotEvents().map(e=>e.seq));
  compare();
  const fixture = new Settlement();
  fixture.input = {agent:{session},log:{turn:1,step:1}};
  fixture.results = []; fixture.contexts = [];
  const block = {id:"same-public-id",name:"example",arguments:"{}"};
  let nested=false,attempts=0;
  attach(session,(_mode,[,name])=>name==="session/event" && nested ? [()=>{
    attempts++;
    assert.throws(()=>session.append("session/title",{title:"nested"}),/reenter/);
  }] : []);
  const first = fixture.start(block);
  writes.push(".single"); compare();
  for (const size of [0,1,4]) {
    const prior = session.seq;
    const events = session.append(Array.from({length:size},()=>["session/title",{title:"fixture"}]));
    check.observe("(assigned "+prior+" (.batch "+size+")).toArray",events.map(e=>e.seq));
    writes.push("(.batch "+size+")"); compare();
  }
  const prior = session.seq;
  check.observe("(assigned "+prior+" .plugin).toArray",[appendPluginRecord(session,"plugin:fixture/record",{sample:true})]);
  writes.push(".plugin"); compare();
  assert.throws(()=>appendPluginRecord(session,"fixture/record",{sample:true}),/plugin/i);
  writes.push(".noCommit"); compare();
  nested=true;
  const second = fixture.start(block);
  nested=false;
  assert.equal(attempts,1);
  writes.push(".single"); compare();
  for (const seq of [second,first]) {
    fixture.commit(block,{content:[],isError:false},seq);
    const event = session.snapshotEvents().at(-1);
    check.observe("Pure.dshResultSources (Pure.journalSingleSeq "+seq+")",event.sourceEventSeqs);
    assert.equal(session.snapshotEvents()[seq].type,"tool/call");
    assert.equal(session.snapshotEvents()[seq].data.callId,event.data.message.toolCallId);
    writes.push(".single"); compare();
  }
}
console.log("Recorded "+check.write()+" restore, journal write and tool reference observations.");
