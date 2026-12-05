const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const path = require("node:path");
const {randomUUID} = require("node:crypto");
const [compiler, dsh, out] = process.argv.slice(2);
const {file, load, declarations, methods} = require("./source-fixture.cjs")(compiler, dsh);
const {ts, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {registry, session, setSandboxMode} = require("./policy-cache-fixture.cjs")(compiler, dsh);
const {oracle, literal} = require("./oracle.cjs");

function classSource(tree, name) {
  return only(tree, n => ts.isClassDeclaration(n) && n.name?.text === name).getText();
}
const format = file("storage/storage-json/src/format.ts");
const codec = load(declarations(format, ["serializeRecord", "parseRecord"]), "({serializeRecord, parseRecord})");
const atomic = file("storage/storage-json/src/atomic.ts");
const unitTree = file("storage/storage-json/src/per-record-unit.ts");
const domainTree = file("storage/storage-domain/src/domain.ts");
const specTree = file("session/session-projection-cache/src/spec.ts");
const cacheTree = file("session/session-projection-cache/src/index.ts");
const spec = load(declarations(specTree, ["projectionCacheDomainSpec"]), "projectionCacheDomainSpec",
  {defineDomain: x => x, domainTable: x => x, checkpointRecord: {}});
assert.equal(spec.layout, "per-record");
const descriptor = {...spec, tables: Object.keys(spec.tables), hasGlobal: false};
const names = ["lifecycleIdentityOf", "identityOf", "identityMatches", "currentLifecycleMatches", "lifecycleIdentityMatches"];
const ids = load(declarations(cacheTree, names), "({" + names.join(",") + "})", {SessionLogOffset: x => x});
const Cache = methods(cacheTree, ["recordFor", "hydratePrepared", "requireTable"], {...ids, SessionLogOffset: x => x});
const Domain = load(declarations(domainTree, ["noop"]) + classSource(domainTree, "KvTableImpl") +
  "\n" + classSource(domainTree, "DomainImpl"), "DomainImpl", {StorageError: class extends Error {}});
const audit = oracle(out, "PolicyPublicationObservations", "PolicyPublication", [
  "open PolicyPublication PolicyPersistence PolicyCache",
  'private def hdr : Header := ⟨4,12,some "/fixture",false,0⟩',
  'private def entry (n : Int) (m : String) : Record (Option String) := ⟨"one", identity hdr, ⟨1,n,some (some m)⟩⟩',
  'private def mark (r : Option (Record (Option String))) := (r.map (fun x => x.row.watermark)).getD (-1)',
  'private def readMode (r : Option (Record (Option String))) (log : List E) := match prepared mode none 1 r "one" hdr (numbered 0 log) with | .ok _ m => m.getD "unset" | _ => "error"'
]);

async function compare(root) {
  const injected = new Error("fixture I/O failure");
  let fault;
  const sync = load(declarations(atomic, ["fsyncDirectory"]), "fsyncDirectory", {open: fs.open});
  const writeAtomic = load(declarations(atomic, ["writeAtomic"]), "writeAtomic", {
    ...fs, ...path, randomUUID,
    rename: async (...args) => { if (fault === "beforeRename") throw injected; await fs.rename(...args); },
    fsyncDirectory: async dir => { if (fault === "afterRename") throw injected; await sync(dir); }
  });
  const unitHelpers = ["SAFE_KEY_RE", "assertSafeKey", "acceptedStamps", "readRecord",
    "loadTableRecords", "bootstrapLegacyUnit", "loadPerRecordState", "openPerRecordUnit"];
  const openUnit = load(declarations(unitTree, unitHelpers) + classSource(unitTree, "PerRecordJsonUnit"),
    "openPerRecordUnit", {...fs, ...path, ...codec, writeAtomic});
  const unit = await openUnit(descriptor, root, () => {});
  const records = new Map([["sessions", new Map()]]);
  const domain = new Domain({emit() {}}, spec, unit, records, undefined, () => {});
  const table = domain.table("sessions");
  const {reg, mode} = await registry(true);
  const s = session("one");
  s.header = {id: s.id, version: 4, createdAt: 12, cwd: "/fixture", isSeeded: false};
  mode.stateOf(s);
  const events = [];
  let state = "(⟨none,none⟩ : Slot (Record (Option String)))";
  const schedule = [
    ["beforeRename", "read-only"], ["afterRename", "workspace-write"],
    ["beforeRename", "read-only"], ["acknowledged", "read-only"],
    ["afterRename", "workspace-write"], ["acknowledged", "read-only"]
  ];
  for (const [outcome, next] of schedule) {
    fault = outcome;
    setSandboxMode(s, next);
    events.push("modeRecord " + literal(next));
    const row = {identity: ids.identityOf(s.header, 0), rows: reg.checkpoint(s)};
    const job = table.put(s.id, row);
    if (outcome === "acknowledged") await job;
    else await assert.rejects(job, error => error === injected);
    const fresh = await openUnit(descriptor, root, () => {});
    const saved = (await fresh.loadAll()).tables.sessions;
    await fresh.close();
    state = "(publish " + state + " (entry " + (events.length - 1) + " " + literal(next) + ") ." + outcome + ")";
    for (const [field, source] of [["memory", table], ["file", {get: key => saved[key]}]]) {
      audit.observe("mark " + state + "." + field, source.get(s.id)?.rows.sandboxMode.seq ?? -1);
      const reopened = session(s.id, s.log);
      reopened.header = s.header;
      const cache = Object.assign(new Cache(), {table: source, ctx: {sessionProjections: reg}});
      cache.hydratePrepared(reopened, reopened.snapshotEvents());
      audit.observe("readMode " + state + "." + field + " [" + events.join(",") + "]", mode.stateOf(reopened));
    }
  }
  await domain.close();
}

(async () => {
  const dir = await fs.mkdtemp(path.join(out, "policy-table-"));
  try { await compare(dir); } finally { await fs.rm(dir, {recursive: true, force: true}); }
  console.log("Recorded " + audit.write() + " JSON permission-cache publication and hydration observations.");
})().catch(error => { console.error(error); process.exitCode = 1; });
