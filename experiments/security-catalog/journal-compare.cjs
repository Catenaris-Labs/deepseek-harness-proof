// Exercise the stock Session append routes and the tool settlement methods.
// Surface and observer callbacks are fixture interfaces at the journal boundary.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle} = require("./oracle.cjs");
const check = oracle(out,"JournalObservations","JournalSeq",["open JournalSeq"]);
const source = file("core/session/src/index.ts");
const members = source.statements.find(n => n.name?.text === "Session").members;
const ctor = members.find(m => m.getText().startsWith("private constructor("));
const selected = ["fromRestore","append","#appendEvents","#appendRecord","commit","publicationEntry"];
const required = ["validateSessionHeader","validateRestoredSessionHeader","snapshotAppend","createAppendEvent"];
const attachments = new WeakMap();
const env = {
  attachments, SessionSeq:x=>x, SessionLogOffset:x=>x, SESSION_FORMAT_VERSION:2,
  isAbsolute:require("node:path").isAbsolute, deepFreeze:Object.freeze,
  snapshotJsonValue:structuredClone, validateSessionEventData(){}, assertSessionEventEnvelope(){},
  assertPluginRecordEvent(){}, SurfaceManager:class {validateNext(){} prepareBatch(){return ()=>{};}},
  collectSessionCallbacks(){return [];}, invokeContainedSessionObservers(){},
};
const Session = load(declarations(source,required)+"\nclass Session {log=[]; get seq(){return this.log.length;}\n"+
  ctor.getText()+"\n"+members.filter(m=>m.body && selected.includes(m.name?.getText())).map(m=>m.getText()).join("\n")+
  '\nplugin(){return this.#appendRecord("fixture/record",{sample:true});} }',"Session",env);
const Settlement = methods(file("core/tools/src/batch.ts"),["start","commit"],{createToolResultMessage:x=>x});
const header = {id:"session",version:2,createdAt:0,cwd:"/fixture",isSeeded:false};
const nums = xs => "["+xs.join(",")+"]";
for (const seqs of [[],[0],[0,1,2],[0,1,2,3,4],[1],[0,0],[0,2],[1,2,3]]) {
  const seed = seqs.map((seq,i)=>({type:i === seqs.length-1 ? "session/end-seed" : "session/title",seq,time:0,data:{}}));
  let session;
  try {session=Session.fromRestore("session",seed,header,0,"detached");}
  catch (error) {assert.match(String(error),/seed must be contiguous/);}
  check.observe("seedOK 0 "+nums(seqs), !!session);
  if (!session) continue;
  const writes = seqs.length === 0 ? [".single"] : []; // constructor's resume marker
  const compare = () => check.observe("(run "+nums(seqs)+" ["+writes.join(",")+"]).toArray",session.log.map(e=>e.seq));
  compare();
  const fixture = new Settlement();
  fixture.input = {agent:{session},log:{turn:1,step:1}};
  fixture.results = []; fixture.contexts = [];
  const block = {id:"same-public-id",name:"example",arguments:{}};
  const entry = {announcement:"complete",emitCtx:{},carrier:{}};
  attachments.set(session,entry);
  const first = fixture.start(block);
  writes.push(".single"); compare();
  for (const size of [0,1,4]) {
    const prior = session.seq;
    const events = session.append(Array.from({length:size},()=>["session/title",{title:"fixture"}]));
    check.observe("(assigned "+prior+" (.batch "+size+")).toArray",events.map(e=>e.seq));
    writes.push("(.batch "+size+")"); compare();
  }
  const prior = session.seq;
  check.observe("(assigned "+prior+" .plugin).toArray",[session.plugin()]);
  writes.push(".plugin"); compare();
  entry.appending = true;
  assert.throws(()=>session.append("session/title",{}),/reenter/);
  entry.appending = false;
  writes.push(".noCommit"); compare();
  const second = fixture.start(block);
  writes.push(".single"); compare();
  for (const seq of [second,first]) {
    fixture.commit(block,{content:[],isError:false},seq);
    const event = session.log.at(-1);
    check.observe("Pure.dshResultSources (Pure.journalSingleSeq "+seq+")",event.sourceEventSeqs);
    assert.equal(session.log[seq].type,"tool/call");
    assert.equal(session.log[seq].data.callId,event.data.message.callId);
    writes.push(".single"); compare();
  }
}
console.log("Recorded "+check.write()+" restore, journal write and tool reference observations.");
