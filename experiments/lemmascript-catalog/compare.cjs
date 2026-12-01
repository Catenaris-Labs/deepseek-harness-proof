// Compare the projected TS fed to lsc with the original DSH function/methods.
// External callbacks are deterministic inputs. No plugins or tools are started.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, upstream, generated] = process.argv.slice(2);
const {ts, parse, decl} = require("./source.cjs")(compiler);

function load(text, names, bindings = {}) {
  const js = ts.transpileModule(text, {compilerOptions: {target: ts.ScriptTarget.ES2022,
    module: ts.ModuleKind.CommonJS}}).outputText;
  return Function("exports", ...Object.keys(bindings), js + "\nreturn {" + names.join(",") + "}")({}, ...Object.values(bindings));
}
const read = file => fs.readFileSync(path.join(upstream,"packages",file),"utf8");
const prog = (file, names) => load(fs.readFileSync(path.join(generated,file+".ts"),"utf8"), names);

function jobs() {
  const {interruptedJobs} = load(read("jobs/jobs-local/src/recovery.ts"), ["interruptedJobs"]);
  const {jobVisit, jobEmit} = prog("JobProgram", ["jobVisit","jobEmit"]);
  const alphabet = [];
  for (const type of ["job/registered","job/settled"])
    for (const owner of ["owner","other"])
      for (const jobId of ["a","b"]) alphabet.push({type, data: {owner, jobId}});
  alphabet.push({type: "turn/end", data: {}});
  let checked = 0;
  function visit(events) {
    for (const retained of [() => false, id => id === "a", () => true]) {
      const observed = interruptedJobs("owner", events, retained, 123);
      const keys = events.reduce((p,e) => jobVisit(p,"owner",e.type,e.data.owner,e.data.jobId),[]);
      assert.deepEqual(keys.filter(id => jobEmit(retained(id))), observed.map(row => row.jobId));
      for (const row of observed) assert.deepEqual([row.status,row.cause,row.producerReported,row.finishedAt],
        ["failed","interrupted",false,123]);
      checked++;
    }
    if (events.length < 4) for (const event of alphabet) visit([...events,event]);
  }
  visit([]);
  return checked;
}

async function gates() {
  const tree = parse(read("core/tools/src/pipeline.ts"));
  const methods = ["prepare", "serviceAsk"].map(name => decl(tree,name).getText()).join("\n");
  const {Slot} = load("class Slot {\n" + methods + "\n}", ["Slot"], {
    scopeTarget: () => undefined, approvalDenial: () => ({kind:"deny"}),
    APPROVAL_UNAVAILABLE:"unavailable", APPROVAL_REJECTED:"rejected", APPROVAL_CANCELLED:"cancelled",
    toolAbortedBeforeDispatchResult: () => ({}), toolErrorResult: error => {throw error}
  });
  const guardTree = parse(read("core/tools/src/index.ts"));
  const {GuardLayer} = load("class GuardLayer {"+decl(guardTree,"checkGuards").getText()+"}", ["GuardLayer"]);
  const {approve,prepareSlot} = prog("GateProgram",["approve","prepareSlot"]);
  let checked = 0;
  for (const gate of ["allow","ask","deny","cancel"])
    for (const answer of ["absent","allowed-once","rejected","cancelled","unavailable"])
      for (const agent of [false,true])
        for (const bits of [[],[false],[true],[false,true],[true,false]])
          for (const timing of ["normal","entry","afterGate"])
            for (const ready of [false,true]) {
              const slot = new Slot();
              const layer = new GuardLayer();
              layer.guards = {global:{guards:bits.map(b => () => b ? "refused" : undefined)},chainLayers:() => []};
              slot.tools = layer;
              let checkedAtGate = false;
              slot.ctx = {waterfall:async () => {checkedAtGate = true; return {kind:gate}},
                get:() => answer === "absent" ? undefined : {request:async () => answer}};
              slot.createExecution = () => ({kind:ready ? "ready" : "final-result", exec:{agent:agent ? {} : undefined}});
              slot.callerCancelled = () => timing === "entry" || (checkedAtGate && timing === "afterGate");
              slot.materializeFinalResult = x => x;
              const actual = (await slot.prepare({})).kind === "dispatch";
              const decision = gate === "ask" ? (approve(answer !== "absent",agent,answer) ? "allow" : "deny") : gate;
              assert.equal(prepareSlot(ready,timing==="entry",decision,
                timing==="afterGate" && gate==="ask" && agent && answer==="cancelled",bits,timing==="afterGate"),actual);
              checked++;
            }
  return checked;
}
function closeTurns() {
  const tree = parse(read("core/session/src/repair.ts"));
  const moduleText = tree.statements.filter(s => !ts.isImportDeclaration(s)).map(s => s.getText()).join("\n");
  const {openTurnClosers} = load(moduleText, ["openTurnClosers"], {SessionSeq: n => n});
  const {pendingAsk, turnCursor, fixedCancels, terminalTag} =
    prog("CloserProgram", ["pendingAsk","turnCursor","fixedCancels","terminalTag"]);
  const choices = [["turn/start"], ["turn/end"], ["approval/asked","a"], ["approval/asked","b"],
    ["approval/decided","a"], ["approval/decided","b"]];
  let cases = 0;
  function check(events) {
    for (const kind of ["interrupted", "forked"]) {
      let open = false;
      const pending = new Map([["a",false],["b",false]]);
      for (const e of events) {
        open = turnCursor(open, e.type);
        for (const [id, prior] of pending) pending.set(id, pendingAsk(prior, e.type, open, e.data.id === id));
      }
      const rows = openTurnClosers(events, {kind});
      const decisions = rows.filter(e => e.type === "approval/decided");
      assert.deepEqual(decisions.map(e => e.data.id).sort(), [...pending].filter(x => x[1] && fixedCancels(open,kind)).map(x => x[0]));
      assert.ok(decisions.every(e => e.data.outcome === "cancelled"));
      assert.equal(rows.at(-1)?.type, open ? terminalTag() : undefined);
      assert.deepEqual(openTurnClosers(events.concat(rows), {kind}), []);
      cases++;
    }
    if (events.length === 4) return;
    for (const [type,id] of choices) {
      const data = id ? (type === "approval/decided" ? {id, outcome:"allowed-once"} : {id}) : {turn:1};
      check([...events, {type, seq:events.length + 1, time:0, data}]);
    }
  }
  check([]);
  return cases;
}

function gaps() {
  const text = read("jobs/jobs-local/src/ring.ts");
  const {OutputRing} = load(text, ["OutputRing"]);
  const {lostBytes} = prog("Observations", ["lostBytes"]);
  let cases = 0;
  for (const cap of [1,4,9,16]) {
    const ring = new OutputRing();
    for (const chunk of ["", "a", "世界", "🪁", "b"]) {
      ring.append(chunk, undefined, cap);
      for (let cursor = 0; cursor <= ring.total + 1; cursor++) {
        assert.equal(lostBytes(cursor, ring.earliest), ring.readFrom(cursor).lossy);
        cases++;
      }
    }
  }
  return cases;
}

async function downloads() {
  const tree = parse(read("fs/fs-local/src/fsio.ts"));
  const {statTooLarge, streamTooLarge, addChunk} = prog("DownloadProgram", ["statTooLarge","streamTooLarge","addChunk"]);
  const method = decl(tree, "readWholeBytes").getText();
  class FsError extends Error {
    constructor(message, code) { super(message); this.code = code; }
  }
  let cases = 0;
  for (const chunks of [[], [[0]], [[1,2], [3]], [[4], [5,6,7]], [[],[0,255]]]) {
    for (const cap of [0, 1, 2, 3, 4, 8]) {
      for (const size of [0, chunks.flat().length, cap+1]) {
        const {readWholeBytes} = load(method, ["readWholeBytes"], {
          statRegularFile: async () => ({size}), FsError, isAbortError: () => false, fsErrorFromErrno: (_op,_file,e) => e,
          createReadStream: () => chunks.map(xs => Buffer.from(xs))
        });
        let received;
        try { received = [...await readWholeBytes({displayPath:"file",targetKey:"file"}, undefined,cap)]; }
        catch (e) { assert.equal(e.code, "FS_TOO_LARGE"); }
        let count = 0;
        const accepted = !statTooLarge(size,cap) && chunks.every(xs => {
          count = addChunk(count,xs.length); return !streamTooLarge(count,cap);
        });
        assert.deepEqual(received, accepted ? chunks.flat() : undefined);
        cases++;
      }
    }
  }
  return cases;
}

(async () => {
  console.log("Matched " + jobs() + " job histories, " + await gates() + " preparations, " +
    closeTurns() + " turn closures, " + gaps() + " byte cursors and " + await downloads() + " local reads.");
})().catch(e => { console.error(e); process.exitCode = 1; });
