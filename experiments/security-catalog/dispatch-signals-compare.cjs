// Run pinned prepare, dispatch and dispatchToolBody. Only the policy/wrapper,
// registry lookup, and the resolving tool are supplied by the fixture.
const assert = require("node:assert/strict");
const { literal, oracle } = require("./oracle.cjs");
const [compiler, dsh, out] = process.argv.slice(2);
const log = oracle(out, "DispatchSignalObservations", "DispatchSignals", ["open DispatchSignals"]);
const { Service, Slot } = require("./native-approval-fixture.cjs")(compiler, dsh);
const { file, declarations, load, methods } = require("./source-fixture.cjs")(compiler, dsh);
const source = file("core/tools/src/pipeline.ts");
const contract = file("core/tools/src/contracts.ts");
const codes = ["TOOL_ABORTED", "TOOL_ABORTED_BEFORE_DISPATCH"];
const names = ["isAborted", "fuseToolSignals", "toolAbortedResult", "toolAbortedBeforeDispatchResult"];
const helpers = load(declarations(source, names), "({" + names.join(",") + "})",
  load(declarations(contract, codes), "({" + codes.join(",") + "})"));
const Body = methods(source, ["dispatchToolBody", "cancellationResult"], helpers);
const opt = value => value === undefined ? "(none : Option String)" : "(some " + literal(value) + ")";
const nextTurn = () => new Promise(resolve => setImmediate(resolve));
let calls = 0, entries = 0;

async function run(gate, delegates, replaced, early, later, reply = "rejected") {
  const caller = new AbortController();
  const wrapper = replaced ? new AbortController() : caller;
  const sources = { c: caller, w: wrapper };
  const agent = { session: { append() {} } };
  const approval = new Service();
  approval.approvalStateOf = () => ({ turnOpen: true });
  approval.effectivePolicy = () => "ask";
  approval.ctx = { waterfall: async () => reply };
  const exec = { agent, name: "fixture", callId: "slot", signal: caller.signal, arguments: {} };
  const state = { callerSignal: caller.signal, bodyInvoked: false };
  const slot = new Slot();
  slot.dispatchToolBody = Body.prototype.dispatchToolBody;
  slot.cancellationResult = Body.prototype.cancellationResult;
  slot.cancellationStates = new WeakMap([[exec, state]]);
  slot.deferredContexts = new WeakMap([[exec, []]]);
  slot.createExecution = () => ({ kind: "ready", exec });
  slot.tools = { checkGuards: () => undefined };
  slot.materializeFinalResult = value => value;
  slot.createSuccessResult = (_exec, _tool, value) => value;
  slot.normalizeDispatchResult = (_exec, value) => value;
  let seen, bodyCalls = 0, settled = false, resume;
  const pending = new Promise(resolve => { resume = resolve; });
  slot.resolveExecution = () => ({ execute: (_args, ctx) => {
    seen = ctx.signal;
    bodyCalls++;
    return pending;
  } });
  slot.ctx = { get: () => approval, waterfall: async (_scope, event, ctx, next) => {
    if (event === "tools/pre-execute") return { kind: gate };
    assert.equal(event, "tools/execute");
    ctx.signal = wrapper.signal;
    return delegates ? next() : { content: [] };
  } };
  const prepared = await slot.prepare(exec);
  for (const id of early) sources[id].abort(id);
  const c = opt(caller.signal.reason);
  const w = replaced ? "(Wrapper.replaced " + opt(wrapper.signal.reason) + ")" : "(Wrapper.original : Wrapper String)";
  const before = "initial " + c + " " + w;
  const fused = helpers.fuseToolSignals(caller.signal, wrapper.signal);
  log.observe("(" + before + ").getD \"live\"", fused.signal.reason ?? "live");
  fused.dispose();

  const request = prepared.kind === "dispatch" ? slot.dispatch(exec) : Promise.resolve(prepared);
  const result = request.then(value => { settled = true; return value; });
  await nextTurn();
  const stages = "(⟨true,false,false,false,false,false," + delegates + ",false,true⟩ : Approval.Stages)";
  const q = "(⟨true,true,\"ask\",false,false,false," + literal(reply) + "⟩ : Approval.Question)";
  log.observe("Approval.admitsBody " + literal(gate) + " " + q + " (stages " + stages + " " + c + " " + w + ")", state.bodyInvoked);
  assert.equal(bodyCalls, Number(state.bodyInvoked));
  const events = [];
  if (bodyCalls) {
    entries++;
    for (const id of later) {
      if (!sources[id].signal.aborted) events.push(id);
      sources[id].abort(id);
    }
    await nextTurn();
    log.observe("(returnCode " + c + " " + w + " none).isSome", settled);
    log.observe("(deliver (" + before + ") " + JSON.stringify(events) + ").getD \"live\"", seen.reason ?? "live");
  }
  resume({ content: [] });
  const report = await result;
  if (prepared.kind === "dispatch" && delegates) {
    assert.equal(report.kind, "post-result");
    assert.equal(exec.signal, wrapper.signal);
    const code = report.result.isError ? report.result.error.info.code : "ok";
    log.observe("(returnCode " + c + " " + w + " (some " + JSON.stringify(events) + ")).getD \"pending\"", code);
  }
  calls++;
}

(async () => {
  const orders = ["", "c", "w", "cw", "wc"];
  for (const replaced of [false, true]) {
    for (const early of orders) {
      for (const later of early ? [""] : orders) await run("allow", true, replaced, early, later);
      await run("allow", false, replaced, early, "");
      await run("deny", true, replaced, early, "");
      for (const reply of ["allowed-once", "rejected"]) await run("ask", true, replaced, early, "w", reply);
    }
  }
  console.log("DSH signal checks:", log.write(), "prepared calls:", calls, "started bodies:", entries);
})().catch(error => { console.error(error); process.exitCode = 1; });
