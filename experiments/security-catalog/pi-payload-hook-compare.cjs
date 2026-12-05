// Compare the pinned runner, SDK hook and provider call site to the Lean dispatch.
// The retry fixture calls the original SDK-send closure twice without networking.
const assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const {file, load, declarations, methods} = require("./source-fixture.cjs")(compiler, root);
const {decl} = require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle} = require("./oracle.cjs");
const tree = file("coding-agent/src/core/extensions/runner.ts");
const event = "before_provider_request";
const snapshotEventHandlers = load(declarations(tree, ["snapshotEventHandlers"]), "snapshotEventHandlers");
const Runner = methods(tree, ["hasHandlers", "emitBeforeProviderRequest", "emitError"], {snapshotEventHandlers});
const sdk = file("coding-agent/src/core/sdk.ts");
const hook = declarations(sdk, ["transformProviderPayload"]);
const provider = file("ai/src/api/openai-responses.ts");
const next = decl(provider, "nextParams").parent.parent;
const statements = next.parent.statements;
const start = statements.indexOf(next);
assert.ok(start >= 0);
const send = load("async function send(params, options, client, retryProviderRequest, model) {" +
  statements.slice(start, start + 4).map(n => n.getText()).join("\n") + "}", "send");

const proof = oracle(out, "PiPayloadHookObservations", "PiPayloadHook", [`
open PiPayloadHook
namespace HookFixture

structure Memory where
  counts : List Nat := [0,0]
  trace : List Nat := []
  contexts : Nat := 0

def effect (reportFails : Bool) : Effects Nat Nat Memory Unit where
  invoke h root heap :=
    let mutate := (h == 1 || h == 5) && root < 2
    let counts := if mutate then heap.counts.modify root (· + 1) else heap.counts
    let next := { heap with counts, trace := heap.trace ++ [10*h + root] }
    match h with
    | 2 => (next, .ok (some 1))
    | 3 => (next, .ok (some 2))
    | 4 => (next, .ok (some 3))
    | 5 => (next, .error ())
    | _ => (next, .ok none)
  report _ _ heap := if reportFails then none else some { heap with trace := heap.trace ++ [99] }

def observe (mode : Nat) (reportFails : Bool) (first second : Array Nat) : Array (Array Nat) :=
  let registry := if mode = 0 then none else some [first.toList,second.toList]
  let setup := fun (heap : Memory) =>
    if mode = 2 then none else some ({ heap with contexts := heap.contexts+1 },
      if mode = 3 then [second.toList] else [first.toList,second.toList])
  match dispatch registry (({} : Memory),0) setup (effect reportFails) with
  | none => #[]
  | some (heap,root) =>
    let selected := sdkArg 0 (some root)
    #[#[selected,selected], heap.counts.toArray, heap.trace.toArray, #[heap.contexts]]

end HookFixture
`]);

async function sample(mode, reportFails, first, second) {
  const runner = new Runner();
  const roots = [{count: 0}, {count: 0}, null, false];
  const trace = [], attempts = [];
  let contexts = 0;
  const ext = (path, codes) => ({path, handlers: new Map([[event, codes.map(h => async (ev, ctx) => {
    assert.equal(ev.type, event);
    assert.equal(ctx.runner, runner);
    const id = roots.indexOf(ev.payload);
    assert.ok(id >= 0);
    trace.push(10*h + id);
    if ((h === 1 || h === 5) && id < 2) ev.payload.count++;
    if (h === 2) return roots[1];
    if (h === 3) return null;
    if (h === 4) return false;
    if (h === 5) throw Error("fixture:" + path);
    if (h === 6) {
      for (const e of runner.extensions) e.handlers.get(event).splice(0);
      runner.extensions.push({path: "late", handlers: new Map([[event, [() => assert.fail("late handler ran")]]])});
    }
  })]])});
  runner.extensions = [ext("first", first), ext("second", second)];
  runner.createContext = () => {
    contexts++;
    if (mode === 2) throw Error("context failed");
    if (mode === 3) runner.extensions.shift();
    return {runner};
  };
  runner.errorListeners = new Set([e => {
    assert.equal(e.event, event);
    assert.equal(e.error, "fixture:" + e.extensionPath);
    trace.push(99);
    if (reportFails) throw Error("report failed");
  }]);
  const onPayload = load(hook, "transformProviderPayload", {extensionRunnerRef: {current: mode ? runner : undefined}});
  const client = {responses: {create: params => ({withResponse: () => {
    attempts.push(roots.indexOf(params));
    return {data: {}, response: {}};
  }})}};
  let value;
  try {
    await send(roots[0], {onPayload}, client, async run => { await run(); return run(); }, {});
    value = [attempts, roots.slice(0,2).map(x => x.count), trace, [contexts]];
  } catch (err) {
    assert.ok(["context failed", "report failed"].includes(err.message), String(err));
    assert.deepEqual(attempts, []);
    value = [];
  }
  proof.observe("HookFixture.observe " + mode + " " + reportFails + " #[" + first.join(",") +
    "] #[" + second.join(",") + "]", value);
}

(async () => {
  for (const mode of [0,1,2,3]) {
    for (const fails of [false,true]) {
      await sample(mode,fails,[],[]);
      for (const [a,b] of [[[6],[2,1]], [[2,5],[6,3]], [[],[2]], [[4],[5,1]]])
        await sample(mode,fails,a,b);
    }
  }
  for (let a=0; a<=6; a++)
    for (let b=0; b<=6; b++)
      for (const fails of [false,true]) await sample(1,fails,[a],[b,1]);
  console.log("Pi provider hook: " + proof.write() + " native observations");
})().catch(err => {console.error(err); process.exitCode = 1;});
