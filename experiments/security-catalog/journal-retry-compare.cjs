// Controlled filesystem faults at the boundary of the pinned writer. Successful
// operations use real private files. After each persistContiguous attempt read
// the file, cursor, exception chain and call order independently of Lean.
const fs = require("node:fs/promises");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
require("./extract-journal-retry.cjs")(compiler, dsh, out);
const {file, methods, declarations, load} = require("./source-fixture.cjs")(compiler, dsh);
const {format, zstd} = require("./session-format-fixture.cjs")(compiler, dsh);
const tree = file("session/session-persistence-jsonl/src/index.ts");
const storage = file("session/session-persistence-jsonl/src/storage.ts");
const contract = file("session/session-persistence/src/storage-contract.ts");
const meta = {version:4, id:"fixture", cwd:"/fixture", createdAt:1, isSeeded:false};
const Writer = methods(storage, ["persistContiguous", "enqueueChain", "enqueueLive", "drainBuffered", "drainLive"], {
  setTimeout: () => ({}), clearTimeout: () => {}, LIVE_WRITE_BATCH_MAX_DELAY_MS: 1,
  materializeAppendBatch: load(declarations(contract, ["materializeAppendBatch"]), "materializeAppendBatch",
    {snapshotJsonValue: structuredClone}),
  assertContiguous: load(declarations(contract, ["assertContiguous"]), "assertContiguous")
});
const lean = ["import JournalRetry", "open HarnessSecurity.JournalRetry HarnessSecurity.JournalIO"];
const buffers = new Map();
let observations = 0;
function bytes(buffer) {
  const key = buffer.toString("hex");
  if (!buffers.has(key)) {
    const name = "bytes" + buffers.size;
    buffers.set(key, name);
    lean.push("private def " + name + " : ByteArray := ⟨#[" + Array.from(buffer).join(",") + "]⟩");
  }
  return buffers.get(key);
}
const ops = xs => "[" + xs.map(x => "." + x).join(",") + "]";
function check(term, expected) {
  lean.push("#guard (" + term + ") == " + expected);
  observations++;
}

async function run(directory, mode, plans, count = 2, live = false) {
  const destination = path.join(directory, "journal");
  const encoder = methods(tree, ["encodeMaterialization", "encodeEventBatch"], {...format, ...zstd});
  const codec = Object.assign(new encoder(), {compression:mode});
  const existing = {seq:0, time:1, type:"session/title", data:{title:"existing"}};
  const original = Buffer.from(await codec.encodeMaterialization(meta, 0, [existing]));
  await fs.writeFile(destination, original);
  let plan, calls, arrivals;
  function failure(op) {
    const error = new Error(op);
    error.op = op;
    return error;
  }
  function visit(op) {
    calls.push(op);
    if (plan.ops.includes(op)) throw failure(op);
  }
  async function open(name, flag) {
    assert.equal(name, destination);
    const repair = flag === "r+";
    assert.ok(repair || flag === "a");
    visit(repair ? "openRepair" : "openAppend");
    const handle = await fs.open(name, flag);
    return {
      stat() { visit("stat"); return handle.stat(); },
      async writeFile(content) {
        calls.push("write");
        for (const event of arrivals) writer.enqueueLive(event, () => {});
        if (plan.ops.includes("write")) {
          await handle.writeFile(Buffer.from(content).subarray(0, plan.written));
          throw failure("write");
        }
        await handle.writeFile(content);
      },
      async truncate(size) {
        calls.push("truncate");
        if (!plan.ops.includes("truncate") || plan.truncated) await handle.truncate(size);
        if (plan.ops.includes("truncate")) throw failure("truncate");
      },
      sync() { visit(repair ? "syncRepair" : "syncAppend"); return handle.sync(); },
      async close() {
        await handle.close();
        visit(repair ? "closeRepair" : "closeAppend");
      }
    };
  }
  const Disk = methods(tree, ["persistBatch", "appendLines", "rollbackAppend"], {
    logPath: () => destination, open
  });
  const disk = Object.assign(new Disk(), {
    coldLogMemo:new Map(), ensureRootEncoding:async () => {},
    async encodeEventBatch(rows) { visit("encode"); return codec.encodeEventBatch(rows); }
  });
  const writer = Object.assign(new Writer(), {
    buffered:[], chain:Promise.resolve(), access:"write", header:meta, id:meta.id, state:{materialized:true, cursor:1, inheritedEventCount:0},
    ensureLease:async () => {}, storage:disk
  });
  let modelFile = "⟨" + bytes(original) + ",1⟩";
  const event = seq => ({seq, time:seq+1, type:"session/title", data:{title:"日志 🧩 " + seq}});
  const rows = Array.from({length:count}, (_, i) => event(i+1));
  const ids = seq => "[" + seq.map(row => row.seq).join(",") + "]";
  let nextSeq = count+1;
  if (live) for (const row of rows) writer.enqueueLive(row, () => {});
  let modelQueue = ids(rows);
  for (plan of plans) {
    calls = [];
    arrivals = Array.from({length:plan.arrivals ?? 0}, () => event(nextSeq++));
    const offered = live ? [...writer.buffered] : rows;
    const body = Buffer.from(await codec.encodeEventBatch(offered));
    const errors = [];
    try { if (live) await writer.drainLive(); else await writer.persistContiguous(rows); }
    catch (error) {
      for (const e of (error instanceof AggregateError ? error.errors : [error])) {
        assert.ok(typeof e.op === "string", String(e));
        errors.push(e.op);
      }
    }
    const contents = await fs.readFile(destination);
    const schedule = "(faults " + ops(plan.ops) + " " + plan.written + " " + Boolean(plan.truncated) + ")";
    const name = "result" + observations;
    lean.push("private def " + name + " := attempt " + schedule + " (" + modelFile + ") " + bytes(body) + " " + offered.length);
    check(name + ".file.contents", bytes(contents));
    check(name + ".file.cursor", String(writer.state.cursor));
    check(name + ".errors", ops(errors));
    check(name + ".calls", ops(calls));
    if (live) {
      const turn = "turn" + observations;
      lean.push("private def " + turn + " := drainTurn (fun (xs : List Nat) => if xs == " +
        ids(offered) + " then " + bytes(body) + " else ByteArray.empty) " + schedule +
        " ⟨" + modelFile + "," + modelQueue + "⟩ " + ids(arrivals));
      check(turn + ".buffered", ids(writer.buffered));
      check(turn + ".file.contents", bytes(contents));
      check(turn + ".file.cursor", String(writer.state.cursor));
      modelQueue = turn + ".buffered";
    }
    modelFile = name + ".file";
  }
}

async function main() {
  const root = await fs.mkdtemp(path.join(out, "journal-retry-"));
  try {
    const fault = (ops = [], written = 0, truncated = false) => ({ops, written, truncated});
    for (const mode of ["none", "zstd"]) {
      await run(root, mode, [fault()], 0);
      await run(root, mode, [fault(["write"], 0), fault(["write"], 7),
        fault(["write"], 10000), fault(["syncAppend"]), fault()]);
      await run(root, mode, [
        {...fault(["write"], 9), arrivals:2}, {...fault(["syncAppend"]), arrivals:1}, fault()
      ], 2, true);
      for (const op of ["encode","openAppend","stat","closeAppend"]) await run(root, mode, [fault([op])]);
      for (const op of ["closeAppend","openRepair","truncate","syncRepair","closeRepair"]) {
        for (const failure of ["write","syncAppend"]) await run(root, mode, [fault([failure,op],5)]);
      }
      await run(root, mode, [fault(["write","truncate"],6,true)]);
      await run(root, mode, [fault(["write","truncate","closeRepair"],6)]);
      await run(root, mode, [fault(["stat","closeAppend"])]);
    }
    await fs.writeFile(path.join(out,"JournalRetryObservations.lean"), lean.join("\n") + "\n");
    console.log("Journal retry file, cursor, error and call-order observations:", observations);
  } finally {
    await fs.rm(root, {recursive:true, force:true});
  }
}

main().catch(error => { console.error(error); process.exitCode = 1; });
