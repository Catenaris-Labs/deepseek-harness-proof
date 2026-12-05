// Use the same real SDK, adapter, terminal event handler and file writer
// as the status-bearing HTTP tests. Only the in-memory fetch outcome changes.
const assert = require("node:assert/strict");
const {oracle} = require("./oracle.cjs");
const {leanString} = require("./pi-body-compare.cjs");

function nodeTerm(value) {
  const object = value !== null && typeof value === "object";
  const code = value?.code;
  const codeTerm = ["string","number"].includes(typeof code) ? "some "+leanString(String(code)) : "none";
  return "(⟨"+[object,value instanceof Error,leanString(value?.name ?? ""),
    leanString(value?.message ?? ""),codeTerm,leanString(String(value))].join(",")+"⟩ : Node)";
}

function error(message, code, cause) {
  const e = new Error(message);
  if (code !== undefined) e.code = code;
  if (cause !== undefined) e.cause = cause;
  return e;
}

function nested(depth, final) {
  let e = final;
  for (let i = 1; i < depth; i++) e = error("layer "+i, undefined, e);
  return e;
}

module.exports = async function compareConnections(out, trial) {
  const checks = oracle(out, "PiConnectionObservations", "PiConnectionDisplay", ["open PiConnectionDisplay"]);
  const mismatch = () => error("invalid onRequestStart method", "UND_ERR_INVALID_ARG");
  const loop = error("cycle");
  loop.cause = loop;
  const errors = [
    error("short read"), error("Connection error."), error(""), Object.assign(error(""), {name:""}),
    error("  \u00a0detail 🦊  ", 12), error("has E01 already", "E01"), error(" ", false),
    error("fetch failed", undefined, error("terminal", "E_LOCAL")),
    error("TIME OUT"), error("timedout"), error("time", undefined, "out"),
    Object.assign(error("cancelled by transport"), {name:"AbortError"}), error("FetchRequestCanceledException"),
    error("fetch failed", undefined, error("headers timed out", "UND_ERR_HEADERS_TIMEOUT")),
    error("fetch failed", undefined, {message:"invalid onRequestStart method",code:"UND_ERR_INVALID_ARG"}),
    error("fetch failed", undefined, {cause:mismatch()}),
    nested(5,error("visible")), nested(6,error("beyond display depth")), nested(8,mismatch()),
    nested(9,mismatch()), error("subscription_sharing_usage_limit_exceeded"), loop
  ];
  let calls = 0;
  for (const e of errors) {
    const chain = [];
    let value = e;
    // Unroll through the SDK bound, with one extra node to test truncation.
    for (let i = 0; i < 9; i++) {
      chain.push(nodeTerm(value));
      if (!value || typeof value !== "object" || !("cause" in value)) break;
      value = value.cause;
    }
    for (const cancelled of [false,true]) {
      const makeFailure = controller => { if (cancelled) controller.abort(); throw e; };
      const first = await trial("", undefined, "openai", false, "sk-fixture-first", false, makeFailure);
      const second = await trial("", undefined, "openai", false, "sk-fixture-second", true, makeFailure);
      calls += 2;
      assert.deepEqual(first, second);
      const expr = "displayFailure "+chain[0]+" ["+chain.slice(1).join(",")+"] "+cancelled+" "+cancelled;
      checks.observe("("+expr+").reason", first.reason);
      checks.observe("("+expr+").message.toArray", Array.from({length:first.message.length},(_,i)=>first.message.charCodeAt(i)));
    }
  }
  console.log("Pi connection display: "+checks.write()+" observations in "+calls+" terminal requests");
};
