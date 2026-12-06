// Compare the fully synchronous guard scan on inert callbacks. The source
// chooses each callback via its own layer snapshot and native Map iterators.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file, load, methods, declarations } = require("./source-fixture.cjs")(compiler, root);
const store = file("core/scope/src/store.ts");
const Entries = load(only(store, n => ts.isClassDeclaration(n) && n.name?.text === "AnonymousEntries").getText(), "AnonymousEntries");
const parent = {}, child = {};
const scope = file("core/scope/src/index.ts");
const {kScope, scopeOf, scopeChainOf} = load(declarations(scope, ["kScope", "scopeOf", "scopeChainOf"]),
  "({kScope, scopeOf, scopeChainOf})", {scopeParents: new WeakMap([[child, parent]])});
const Layers = load(declarations(store, ["ScopedLayers"]), "ScopedLayers", {scopeOf, scopeChainOf});
const toolTree = file("core/tools/src/index.ts");
const GuardLayer = load(declarations(toolTree, ["GuardLayer"]), "GuardLayer", {AnonymousEntries: Entries});
const Tools = methods(toolTree, ["guard", "checkGuards"]);
const {makeFiber} = require("./scope-effect-fixture.cjs")(compiler, root);
const { Slot } = require("./native-approval-fixture.cjs")(compiler, root);
const lines = [
  "import LiveGuards",
  "open HarnessSecurity.LiveGuards",
  "private def resultTag : Option HarnessSecurity.RestoredDispatch.Guard → String",
  '  | none => "incomplete" | some .pass => "pass" | some .raised => "raised"',
  '  | some (.denial msg info) => if info.isSome then "info:" ++ msg else "denial:" ++ msg',
  '  | some (.reason msg) => "raw:" ++ msg',
];
const list = xs => "[" + xs.join(",") + "]";
const encoded = {pass: ".pass", reason: '(.reason "")', denial: '(.denial "detail" (some .null))', raised: ".raised"};
const append = layer => ({layer});
const remove = (layer, slot) => ({layer, slot});
const reply = (edits = [], answer = "pass") => ({edits, answer});
const editTerm = e => e.slot === undefined ? "(.append " + e.layer + ")" : "(.remove ⟨" + e.layer + "," + e.slot + "⟩)";
let cases = 0;
async function compare(counts, replies, priorRemovals = []) {
  const scheduleEnd = {}, callbackError = {};
  const invoked = [];
  const owner = new Layers(() => new GuardLayer(), () => {});
  const tools = Object.assign(new Tools(), {guards: owner});
  const registrars = [undefined,parent,child].map(key => {
    const fiber = makeFiber();
    return Object.assign(new Tools(), {guards: owner, ctx: {[kScope]: key, effect: fiber.effect.bind(fiber)}});
  });
  const disposers = counts.map(() => []);
  function register(layer) {
    const slot = disposers[layer].length;
    const undo = registrars[layer].guard(() => {
      const r = replies[invoked.length];
      if (!r) throw scheduleEnd;
      invoked.push([layer,slot]);
      for (const e of r.edits) {
        if (e.slot === undefined) register(e.layer);
        else disposers[e.layer][e.slot]?.();
      }
      if (r.answer === "reason") return "";
      if (r.answer === "denial") return {reason: "detail", info: null};
      if (r.answer === "raised") throw callbackError;
    });
    disposers[layer].push(undo);
  }
  counts.forEach((count, layer) => { for (let i=0; i<count; i++) register(layer); });
  for (const {layer,slot} of priorRemovals) disposers[layer][slot]();
  const signal = new AbortController().signal;
  const exec = {agent: child, name: "fixture", callId: "check", arguments: {}, signal};
  const state = {callerSignal: signal, bodyInvoked: false};
  let result, bodyCalls = 0;
  const slot = Object.assign(new Slot(), {
    cancellationStates: new WeakMap([[exec,state]]), deferredContexts: new WeakMap([[exec,[]]]),
    createExecution: () => ({kind: "ready", exec}),
    materializeFinalResult: value => value,
    createSuccessResult: (_exec, _tool, value) => value,
    normalizeDispatchResult: (_exec, value) => value,
    resolveExecution: () => ({execute() { bodyCalls++; return {content: []}; }}),
    ctx: {waterfall: (_scope, event, _ctx, next) => {
      assert.ok(event === "tools/pre-execute" || event === "tools/execute");
      return event === "tools/pre-execute" ? {kind:"allow"} : next();
    }},
    tools: {checkGuards(frame) {
      try {
        const value = tools.checkGuards(frame);
        result = value === undefined ? "pass" : (Object.hasOwn(value, "info") ? "info:" : "denial:") + value.reason;
        return value;
      } catch (error) {
        if (error !== callbackError && error !== scheduleEnd) throw error;
        result = error === scheduleEnd ? "incomplete" : "raised";
        throw error;
      }
    }},
  });
  const prepared = await slot.prepare(exec);
  if (prepared.kind === "dispatch") {
    const report = await slot.dispatch(exec);
    assert.equal(report.kind, "post-result");
    assert.ok(!report.result.isError);
  }
  assert.ok(result !== undefined);
  assert.equal(bodyCalls, Number(state.bodyInvoked));
  const layersTerm = list(counts.flatMap((n,i) => {
    const slots = Array.from({length: n}, (_,slot) => slot)
      .filter(slot => !priorRemovals.some(k => k.layer === i && k.slot === slot));
    return i === 0 || slots.length ? ["beginLayer ⟨" + i + "," + n + "," + list(slots) + "⟩"] : [];
  }));
  const rs = list(replies.map(r => "⟨" + list(r.edits.map(editTerm)) + "," + encoded[r.answer] + "⟩"));
  const trace = list(invoked.map(([layer,slot]) => "⟨" + layer + "," + slot + "⟩"));
  lines.push("#guard (let o := run " + layersTerm + " " + rs + "; (o.calls.map Prod.fst == " + trace +
    ") && (resultTag o.result == " + JSON.stringify(result) + ") && ((resultTag o.result == \"pass\") == " + Boolean(bodyCalls) + "))");
  cases++;
}
async function main() {
  for (const counts of [[0,0,0], [1,0,0], [2,1,1], [0,2,1], [1,1,2]]) {
    for (let target=0; target<3; target++) {
      for (const ops of [[], [append(target)], [remove(target,0)], [remove(target,1), append(target)],
        [remove(target,0), remove(target,1), append(target), remove(target,0)], [append(target), remove(target,0)]]) {
        for (const stop of ["pass","reason","denial","raised"]) {
          await compare(counts, [reply(ops), reply([],stop), ...Array.from({length:6}, () => reply())]);
        }
      }
    }
    await compare(counts, []);
  }
  const finish = Array.from({length: 12}, () => reply());
  for (const prior of [[remove(0,0),remove(1,1)], [remove(1,0),remove(1,1)], [remove(2,0)]]) {
    for (const ops of [[remove(1,0),append(1)], [append(1),remove(1,0)], [remove(0,1),append(0)]]) {
      await compare([2,2,1], [reply(ops), reply([remove(1,1),append(1)]), ...finish], prior);
    }
  }
  assert.equal(cases, 374);
  fs.writeFileSync(path.join(out, "LiveGuardsObservations.lean"), lines.join("\n") + "\n");
  console.log(cases + " DSH live guard scans (ordered registrations, guard result, and native tool entry)");
}
main().catch(error => { console.error(error); process.exitCode = 1; });
