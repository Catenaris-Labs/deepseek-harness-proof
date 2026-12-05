// Drive successive real gateway and preset-service calls against the same
// Session object read by the projection registry. The table is an in-memory
// storage boundary. The JSON publication suite exercises the backend itself.
module.exports = async function compare({compiler, dsh, out, checkSet, initial}) {
  const assert = require("node:assert/strict");
  const {file, load, methods, declarations} = require("./source-fixture.cjs")(compiler, dsh);
  const {session, registry} = require("./policy-cache-fixture.cjs")(compiler, dsh);
  const {oracle} = require("./oracle.cjs");
  const defs = ["open PresetHistory PolicyCache PolicyHistory PolicyPersistence",
    'private def hdr : Header := ⟨4,12,some "/fixture",false,0⟩',
    'private def run (plan : List PresetHistory.Action) := (plan.flatMap (operations "target")).foldl (PolicyHistory.step 1 "target" hdr) PolicyHistory.empty',
    'private def writers (plan : List PresetHistory.Action) := plan.zipIdx.flatMap (fun (a,i) => ((inputOf a).flatMap (rows "target")).map (fun _ => i))',
    'private def stored (s : State) := ((s.slot.memory.bind (fun r => r.row.parsed)).join).getD "unset"',
    'private def hydrated (s : State) := match prepared mode none 1 s.slot.memory "target" hdr (numbered 0 s.events) with | .ok _ m => m.getD "unset" | _ => "error"'];
  const audit = oracle(out, "PresetHistoryObservations", "PresetHistory", defs);
  const tree = file("session/session-projection-cache/src/index.ts");
  const ids = ["identityOf","lifecycleIdentityOf","identityMatches","currentLifecycleMatches","lifecycleIdentityMatches"];
  const identity = load(declarations(tree, ids), "({" + ids.join(",") + "})", {SessionLogOffset: x => x});
  const value = file("util/values/src/index.ts");
  const clone = load(declarations(value, ["hasIntrinsicConstructor","isIntrinsicObjectPrototype","hasPlainArrayPrototype",
    "hasPlainObjectPrototype","enumerableStringKeys","walkJsonValue","snapshotJsonValue"]), "snapshotJsonValue");
  const Cache = methods(tree, ["write","coldSnapshot","hydratePrepared","recordFor","markClean","put","requireTable"],
    {...identity, snapshotJsonValue: clone, SessionLogOffset: x => x});
  const s = session("target"), neighbour = session("neighbour");
  s.header = {id:s.id,version:4,createdAt:12,cwd:"/fixture",isSeeded:false};
  const {reg, mode, approval} = await registry();
  const values = new Map(), states = new Map(), plan = [];
  const writerPositions = [];
  let gate, lastPut, callCount = 0;
  const cache = Object.assign(new Cache(), {dirty:new Map(),
    table:{get:id=>values.get(id), put:(id,row)=>{values.set(id,row); return lastPut=Promise.resolve();}},
    ctx:{sessionProjections:reg,sessions:{get:id=>id===s.id?s:neighbour,flush:()=>gate.promise}}});
  const approvalChecks = require("./approval-projection-compare.cjs")({compiler,dsh,out,sharedDefs:defs,cache,approval,session});
  async function call(subject, target, options={}) {
    const before = subject.snapshotEvents().length;
    const sample = await checkSet({subject,target,start:states.get(subject) ?? initial,...options});
    states.set(subject,sample.state);
    const name = "request" + callCount++;
    defs.push("private def " + name + " := " + sample.call);
    const appended = subject.snapshotEvents().length - before;
    if (subject === s) for (let i = 0; i < appended; i++) writerPositions.push(plan.length);
    plan.push(".call " + name);
    await observe();
    return appended;
  }
  async function observe() {
    const term = "(run [" + plan.join(",") + "])";
    const log = s.snapshotEvents();
    audit.observe("(writers [" + plan.join(",") + "]).toArray", writerPositions);
    audit.observe(term + ".events.toArray.map (fun e => #[e.tag,e.mode,e.policy])",
      log.map(e=>[e.type,e.data.mode ?? "",e.data.policy ?? ""]));
    const disk = values.get(s.id)?.rows.sandboxMode;
    audit.observe("stored " + term, disk?.val ?? "unset");
    audit.observe("(" + term + ".slot.memory.map (fun r => r.row.watermark)).getD (-1)", disk?.seq ?? -1);
    const reopened = session(s.id,log);
    reopened.header = s.header;
    cache.hydratePrepared(reopened,reopened.snapshotEvents());
    audit.observe("hydrated " + term, mode.stateOf(reopened) ?? "unset");
    await approvalChecks.inspect(plan,s,false);
  }
  await call(s,"read-only");
  gate = Promise.withResolvers();
  const delayed = cache.write(s);
  plan.push(".live 1");
  await call(neighbour,"danger-full-access");
  assert.equal(await call(s,"danger-full-access",{rule:"otherSession"}),0);
  assert.equal(await call(s,"danger-full-access",{limit:2}),2);
  await approvalChecks.inspect(plan,s,true);
  await call(s,"danger-full-access");
  cache.coldSnapshot(s.header,0,s.snapshotEvents());
  assert.ok(lastPut);
  await lastPut;
  plan.push(".cold 2",".settle 2 (some .acknowledged)");
  await observe();
  await approvalChecks.inspect(plan,s,true);
  gate.resolve();
  await delayed;
  plan.push(".settle 1 (some .acknowledged)");
  await observe();
  assert.equal(await call(s,"auto",{admit:false}),0);
  await call(s,"workspace-write",{owner:true});
  assert.equal(await call(s,"workspace-write"),0);
  await call(s,"read-only",{owner:true});
  assert.ok(neighbour.snapshotEvents().length > 0);
  approvalChecks.finish();
  console.log("Recorded " + audit.write() + " preset RPC log, checkpoint and mode recovery observations.");
};
