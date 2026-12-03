const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const {file, load, declarations} = require("./source-fixture.cjs")(compiler, dsh);
const {oracle, literal} = require("./oracle.cjs");
const controllerSource = file("api/session-controller/src/commands.ts");
const sessionSource = file("core/session/src/index.ts");
function members(tree, className, names) {
  const cls = tree.statements.find(node => node.name?.text === className);
  return names.map(name => {
    const matches = cls.members.filter(node => node.name?.text === name);
    assert.equal(matches.length, 1, name);
    return matches[0].getText();
  }).join("\n");
}
const controllerMethods = members(controllerSource, "SessionCommandController",
  ["promptReceipts", "hasPromptRequest", "prompt"]);
const SessionLogOffset = n => n;
class RemoteError extends Error {}
const resolver = load(declarations(controllerSource,["resolvePromptFileReceipts"]),"resolvePromptFileReceipts",{RemoteError});
const Controller = load("class Controller {" + controllerMethods + "}", "Controller", {
  SessionLogOffset, resolvePromptFileReceipts:resolver, createUserMessage:x=>x,
  RemoteError, AttachmentError:class extends Error {}, remoteErrorOf:e=>e instanceof RemoteError ? e : undefined
});
const sessionMethods = members(sessionSource, "Session", ["seq", "snapshotEvents"]);
const Session = load("class Session {" + sessionMethods + "}", "Session", {SessionLogOffset});
const defs = ["open PromptHistory", "set_option maxRecDepth 10000"];
const check = oracle(out, "PromptHistoryObservations", "PromptHistory", defs);
const leanList = xs => "[" + xs.join(",") + "]";
const controller = new Controller();
const reqs = ["A","B","C","D","E","none"];
const ids = ["a","b","c","d","e","f"];
let serial = 0;
const splice = "agent/inbox/spliced";
const user = "user/message";
const msg = (id, kind, rpcId) => ({id,source:rpcId === undefined ? {kind} : {kind,rpcId}});
const dummy = msg("", "unused");
function messageTerm(m) {
  const rhs = m.source.rpcId === undefined ? "none" : "some "+literal(m.source.rpcId);
  return "⟨"+[literal(m.id), literal(m.source.kind), rhs].join(",")+"⟩";
}
function makeSession(inherited) {
  const s = new Session();
  Object.assign(s, {id:"same-public-id", log:[], inheritedEventCount:inherited});
  return {s, events:[], cursor:"({} : Cursor)"};
}
function append(world, tag, payload, removed = []) {
  const {s,events} = world;
  const seq = s.log.length;
  s.log.push({seq,type:tag,data:tag === splice ? {inserted:payload,removed} : payload});
  s.eventsSnapshot = undefined;
  const one = tag === user ? payload : dummy;
  const inserted = tag === splice ? payload : [];
  events.push("⟨"+seq+","+literal(tag)+","+messageTerm(one)+","+leanList(inserted.map(messageTerm))+"⟩");
}
async function observe(world, invokePrompt = false) {
  const {s,events} = world;
  const name = "cursor"+serial++;
  defs.push("private def "+name+" := refresh "+s.inheritedEventCount+" "+leanList(events)+" "+world.cursor);
  world.cursor = name;
  const answers = reqs.map(id => controller.hasPromptRequest(s,id));
  const state = controller.promptReceipts.get(s);
  check.observe(name+".offset", state.offset);
  for (const id of ids) check.observe(name+".cache.seen "+literal(id), state.messages.has(id));
  for (const [i,rid] of reqs.entries()) {
    check.observe(name+".cache.known "+literal(rid), answers[i]);
    if (invokePrompt && answers[i]) {
      // Only resolveAgent is provided. On a cache hit the actual prompt returns
      // before reading content, modes, attachment services or the sending agent.
      controller.resolveAgent = async () => ({session:s});
      const ack = await controller.prompt({sessionId:s.id,requestId:rid},{kind:"user",rpcId:rid});
      check.observe(name+".cache.known "+literal(rid), ack.accepted);
    }
  }
}
async function admission(phase,kind,shadow,failSend) {
  const w = makeSession(shadow ? 1 : 0);
  if (shadow) append(w,splice,[msg("a","user","A")]);
  const chunks = [[],[],[],[]];
  if (shadow) chunks[0].push(w.events[0]);
  const record = slot => {
    append(w,user,msg("a",kind,"A"));
    chunks[slot].push(w.events.at(-1));
  };
  if (phase === "entry") record(0);
  const c = new Controller();
  const attempts = [];
  const agent = {session:w.s,id:"same-public-id",model:{current:()=>undefined},followup:m=>{
    attempts.push(m.content.map(p=>p.type));
    if(failSend) {
      if (phase === "send") record(3);
      throw Error("fixture send failure");
    }
  }};
  c.resolveAgent = async () => agent;
  c.agents = {serializeImageAdmission: async (_,fn) => {
    if (phase === "serialized") record(1);
    return fn();
  }};
  c.ctx = {agents:{get:()=>agent},attachments:{admitPromptContent:async parts=>{
    if (phase === "content") record(2);
    if (phase === "catch") {
      record(3);
      throw Error("fixture admission failure");
    }
    return parts;
  }},fileUploads:{bindPrompt:()=>({commit(){},[Symbol.dispose](){}})}};
  const actual = await c.prompt({sessionId:w.s.id,mode:"queue",requestId:"A",content:[
    {type:"image",data:"AA==",mediaType:"image/png"}]}, {kind:"user",rpcId:"A"}).then(x=>x.accepted,()=>false);
  const name = "admission"+serial++;
  const content = phase === "catch" ? "fun _ => none" : 'fun _ => some ["image"]';
  defs.push("private def "+name+' : ReceiptBinding.Result String := ReceiptBinding.admit {} {} [.plain "image" "AA=="] "A" ('+
    'queried ⟨false,false,true,('+content+'),false,true,true,false,fun _ s => (s,'+(!failSend)+')⟩ '+
    w.s.inheritedEventCount+' "A" '+chunks.map(leanList).join(" ")+")");
  check.observe(name+".accepted",actual);
  check.observe("("+name+".attempted.map List.toArray).toList.toArray",attempts);
}

async function run() {
  // Child prefix: two first occurrences only in inherited data.
  const child = makeSession(2), sibling = makeSession(0);
  append(child,splice,[msg("a","user","A"),msg("b","retry","B")]);
  append(child,user,msg("a","user","C"));
  await observe(child);
  append(sibling,user,msg("a","user","A"));
  await observe(sibling,true);
  append(child,splice,[msg("a","user","A"),msg("b","user","B"),msg("c","other","C")]);
  append(child,user,msg("c","retry","C"));
  await observe(child);
  append(child,splice,[],[msg("d","user","D")]);
  append(child,"session/title",msg("d","user","D"));
  append(child,user,msg("d","retry","D"));
  await observe(child,true);
  await observe(child,true);
  append(child,splice,[msg("e","user"),msg("e","user","E"),msg("f","user","A")]);
  await observe(child,true);
  await observe(sibling,true);
  const cold = makeSession(2);
  cold.s.log = child.s.log.slice();
  cold.events = child.events.slice();
  await observe(cold,true);
  // Different read schedules over the same history and duplicates within a single batch.
  for (const interval of [1,2,5]) {
    const w = makeSession(0);
    for (let i=0;i<8;i++) {
      const id = ids[i % ids.length], rid = reqs[(i+1)%5];
      append(w,i%3===0?user:splice,i%3===0?msg(id,"retry",rid):[msg(id,"user",rid),msg(id,"user","E")]);
      if ((i+1)%interval===0) await observe(w);
    }
    await observe(w,true);
  }
  for (const phase of ["entry","serialized","content","catch","send","none"]) {
    for (const kind of ["user","retry","other"]) for (const shadow of [false,true]) {
      await admission(phase,kind,shadow,phase === "send");
    }
  }
  console.log("Recorded "+check.write()+" prompt history and duplicate acknowledgment observations.");
}
run().catch(error => {console.error(error);process.exitCode=1;});
