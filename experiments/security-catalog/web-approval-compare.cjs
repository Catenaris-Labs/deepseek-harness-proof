// Run the scoped listener installed by remoteEventSource through the real
// forwarding queue, result RPC, approval service and final Slot.prepare call.
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const {file, declarations, load} = require("./source-fixture.cjs")(compiler, dsh);
const {ts, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {literal, oracle} = require("./oracle.cjs");
const feed = require("./event-source-fixture.cjs")(compiler, dsh);
const gateway = require("./approval-gateway-fixture.cjs")(compiler, dsh);
const observeService = require("./approval-observer.cjs")(compiler, dsh);
const {Slot} = require("./native-approval-fixture.cjs")(compiler, dsh);
const api = file("api/remotes/src/index.ts");
const queueSource = only(api, n => ts.isClassDeclaration(n) && n.name?.text === "RemoteEventQueue");
const Queue = load(declarations(api, ["remoteEventSourceEndReason"]) + "\n" + queueSource.getText(),
  "RemoteEventQueue", {Deque: feed.Deque});
const allowlist = load(declarations(file("api/remotes/src/remote-events.ts"), ["API_REMOTE_FORWARDED_EVENTS"]),
  "API_REMOTE_FORWARDED_EVENTS");
const sourceCode = declarations(api, ["remoteEventSource", "forwardWaterfall"]);
const definitions = [
  "open HarnessSecurity.WebApproval",
  'private def outputs (rows : List Lean.Json) := rows.map (fun row => #[Fork.kind row, Fork.txt (Fork.data row) "id", if Fork.kind row == "approval/asked" then Fork.txt (Fork.data row) "toolName" else Fork.txt (Fork.data row) "outcome"]) |>.toArray',
  'private def live : DshLiveApproval.State := ⟨[(0,⟨"client",0,true⟩)],1,some [0]⟩',
  'private def remaining : DshLiveApproval.State := ⟨[(0,⟨"client",0,true⟩),(1,⟨"second",1,true⟩)],2,some [1]⟩',
];
const proof = oracle(out,"WebApprovalObservations","WebApproval",definitions);
const roster = oracle(out,"ApprovalRosterDispatchObservations","ApprovalProfile",
  [...definitions,"open HarnessSecurity.ApprovalProfile"]);
const {bus} = require("./approval-registry-fixture.cjs")(compiler,dsh);
const untilIdle = () => new Promise(resolve => setImmediate(resolve));

async function exercise({raw = "allowed-once", kind = "result", scope = "same", closed = false,
  fallback = "default", timing = "normal", guard = false, ignoredFirst = false, missing = false, partialNext = false} = {}) {
  const ticks = [], rows = [], events = bus();
  const signal = new AbortController(), queueLifetime = new AbortController();
  const agent = {id:"session", ctx:{effect:setup => setup()}, session:{
    append(tag, data) {
      rows.push([tag, data.id, data.toolName ?? data.outcome]);
      if (tag === "approval/decided" && timing === "after") signal.abort();
    },
  }};
  const other = {id: agent.id};
  const carrier = scope === "absent" ? undefined : scope === "other" ? other : agent;
  const Service = observeService((marker, _input, value) => {
    ticks.push(marker === "answer" || marker === "failed" ? "normalize" : marker);
    if (marker === "answer" && timing === "between") queueMicrotask(() => signal.abort());
    return value;
  }, "audit", () => carrier);
  const queued = Promise.withResolvers();
  class WatchQueue extends Queue {
    push(frame) {
      if (closed) this.end(Error("closed queue"));
      const accepted = super.push(frame);
      if (accepted) queued.resolve();
      return accepted;
    }
  }
  const makeSource = load(sourceCode, "remoteEventSource", {RemoteEventQueue:WatchQueue,
    API_REMOTE_FORWARDED_EVENTS:allowlist, carrierKeyOf:x => x === agent || x === other ? x : undefined});
  const stream = makeSource(events)(queueLifetime.signal);
  const service = Object.assign(new Service(), {effectivePolicy:() => "ask", approvalStateOf:() => ({turnOpen:true})});
  let calls = 0;
  if (fallback !== "default") events.on("approval/request", () => {
    calls++;
    if (fallback === "fail") throw Error("local continuation rejected");
    return fallback;
  });
  service.ctx = {waterfall(bound, name, request, next) {
    const terminal = () => { calls++; return next(); };
    return bound === undefined ? events.waterfall(name, request, terminal) : events.waterfall(bound, name, request, terminal);
  }};
  const slot = new Slot();
  const exec = {name:"probe", arguments:{}, agent, signal:signal.signal, callId:"call"};
  let checks = [];
  slot.ctx = {get:() => service, waterfall:async () => ({kind:"ask"})};
  slot.createExecution = () => ({kind:"ready",exec});
  slot.callerCancelled = () => { checks.push(signal.signal.aborted); return signal.signal.aborted; };
  slot.tools = {checkGuards:() => guard ? {reason:"guard"} : undefined};
  slot.materializeFinalResult = result => result;
  const preparing = slot.prepare(exec);
  if (scope === "same" && !closed) {
    await queued.promise;
    const item = await stream.next();
    assert.equal(item.value.context.subject, agent);
    assert.equal(item.value.event, "approval/request");
    const Gateway = gateway(() => "event");
    const gw = new Gateway(), peer = feed.peer("owner");
    const client = {id:"client",answers:true,peer,deliveries:new Map(),queue:{push(){}}};
    gw.remoteEventClients = new Map([[client.id,client]]);
    const second = feed.peer("owner");
    if (partialNext) gw.remoteEventClients.set("second",
      {id:"second",answers:true,peer:second,deliveries:new Map(),queue:{push(){}}});
    gw.pendingRemoteEvents = new Map();
    gw.startRemoteEvent(item.value);
    assert.ok(client.deliveries.has("event"));
    const rpc = (caller, outcome, id = client.id) => gw.dispatchRpc("answer",
      {args:{eventId:"event",clientId:id,outcome}},caller.signal,caller);
    if (ignoredFirst) {
      const attempt = await rpc(feed.peer("owner"), {kind:"result",value:"rejected"});
      assert.equal(attempt.ok, false);
      assert.ok(client.deliveries.has("event"));
    }
    const outcome = kind === "result" ? (missing ? {kind} : {kind,value:raw}) :
      kind === "rejected" ? {kind,error:{name:"Error",message:"declined"}} : {kind};
    if (partialNext) {
      assert.ok((await rpc(peer, {kind:"next"})).ok);
      const pending = gw.pendingRemoteEvents.get("event");
      assert.deepEqual([...pending.deliveries].map(c => c.id), ["second"]);
      assert.equal(calls, 0);
    }
    const accepted = partialNext ? rpc(second, outcome, "second") : rpc(peer, outcome);
    if (timing === "before") signal.abort();
    assert.equal((await accepted).ok, true);
    assert.equal(gw.pendingRemoteEvents.size, 0);
  }
  const prepared = await preparing;
  await untilIdle();
  queueLifetime.abort();
  await stream.return();
  assert.equal(rows.length, 2);
  const wire = missing ? "none" : "(Lean.Json.parse " + literal(JSON.stringify(raw)) + ").toOption";
  const termAnswer = kind === "result" ? "(.result (WebApproval.wireText " + wire + "))" : "." + kind;
  const sender = partialNext ? '"second","event",1' : '"client","event",0';
  const submit = '⟨' + sender + ',"owner","answer",false,' + termAnswer + "⟩";
  const downstream = fallback === "fail" ? ".failed" : "(.value " + literal(fallback === "default" ? "unavailable" : fallback) + ")";
  const scoped = "⟨" + (scope === "absent" ? "none" : scope === "other" ? "some 1" : "some 0") + ",some 0," + !closed + "⟩";
  const active = partialNext ? "remaining" : "live";
  const attempt = "(⟨" + scoped + ',"event",' + active + "," + submit + "," + downstream + "⟩ : Attempt)";
  const clock = "[" + ticks.map(t => "." + t).join(",") + "]";
  const checked = '⟨true,true,true,true,true,false,' + guard + "," + (checks[1] ?? false) + "," + (checks[2] ?? false) + ',"ask"⟩';
  const run = "(WebApproval.run " + attempt + " " + clock + " " + checked + ' [] [] ⟨"audit","probe",some "call",none⟩ .null .null)';
  proof.observe("(" + attempt + ".source == .next)", calls === 1);
  proof.observe(run + ".2", prepared.kind === "dispatch");
  proof.observe("outputs " + run + ".1", rows);
  const changes = fallback === "default" ? "[]" : '[.add "approval/request" 0 false false]';
  const registered = "(snapshot (replay (boot profileWEB 0) " + changes + ") false (fun _ => true))";
  const composed = "(dispatchChain " + attempt + " " + registered + " 0 (fun _ _ => " + downstream + ") " +
    clock + " " + checked + ' [] [] ⟨"audit","probe",some "call",none⟩ .null .null)';
  roster.observe(composed + ".2", prepared.kind === "dispatch");
  roster.observe("outputs " + composed + ".1", rows);
  if (timing === "between") assert.deepEqual(ticks, ["normalize","abort","deliver"]);
}
async function main() {
  const cases = [];
  for (const raw of ["allowed-once","rejected","cancelled","unrecognized"])
    for (const timing of ["normal","before","between","after"]) cases.push({raw,timing});
  for (const fallback of ["default","allowed-once","fail"]) {
    cases.push({kind:"next",fallback}, {closed:true,fallback}, {scope:"absent",fallback}, {scope:"other",fallback});
  }
  cases.push({kind:"rejected"}, {guard:true}, {ignoredFirst:true});
  for (const raw of [null, true, 1, ["allowed-once"], {value:"allowed-once"}]) cases.push({raw});
  cases.push({missing:true}, {partialNext:true}, {partialNext:true,kind:"next",fallback:"allowed-once"});
  for (const cfg of cases) await exercise(cfg);
  console.log("Web approval forwarding:", cases.length, "cases,", proof.write(), "observations,", roster.write(), "registry/dispatch observations");
}
function stalled() { console.error("Pending Web approval comparison"); process.exitCode = 1; }
process.once("beforeExit", stalled);
main().catch(e => {console.error(e); process.exitCode=1;}).finally(() => process.off("beforeExit", stalled));
