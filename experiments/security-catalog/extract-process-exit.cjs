const fs = require("node:fs");
const path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { decl, only, ts, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, dsh);
const source = name => file("subprocess/subprocess-local/src/" + name + ".ts");
const service = source("index");
pinned(decl(service, "spawn"), "392c725aaef8fa4082ce5278426edb394dd4f93e1c251fa7ebb249b1b2642959");
pinned(decl(service, "disposeManagedProcesses"), "c044e93a26504e55f32c44c048d9558d6aab2815b9e0c6d1cfb40bc667fdb062");
pinned(decl(source("managed-owner"), "waitWithAbort"), "e2ca248eb3d5e8eca74a9e0f1fac0a2bf285fbc0e4f02fdf271b2046ecec846c");
const binding = pinned(decl(source("spawn"), "bindManagedProcess"), "121c92e918824d87c177aeaf230fca5841c43818b5a8e923c14be74ddaaadb26");

function guard(name, signature, adapt = text => text) {
  const condition = only(decl(binding, name), ts.isIfStatement).expression.getText();
  return "function " + signature + ": boolean { return " + adapt(condition) + "; }";
}
const retry = only(decl(binding, "observeRangeExit"), n =>
  ts.isIfStatement(n) && n.thenStatement.getText().includes("rangeExitObservation = undefined"));
fs.writeFileSync(path.join(out, "ProcessExitProgram.ts"), [
  guard("terminateWithReason", "terminationStopped(rangeExitObserved: boolean, terminationStarted: boolean)"),
  guard("kill", "signalStopped(rangeExitObserved: boolean)"),
  guard("waitForExit", "immediateExit(rangeExitObserved: boolean)"),
  "function retryExit(settled: boolean, hasCleanup: boolean): boolean { return " +
    retry.expression.getText().replace("scheduleOwnerCleanup()", "hasCleanup") + "; }",
].join("\n") + "\n");
