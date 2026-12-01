// Observe entry into the native tool body. Callback results, the scheduler
// selecting this slot, and signal observations are the inputs of the projection.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, upstream, output] = process.argv.slice(2);
const {ts, parse, only, decl, pinned} = require("./source.cjs")(compiler);
const read = file => parse(fs.readFileSync(path.join(upstream, "packages/core/tools/src", file), "utf8"));
const pipeline = read("pipeline.ts");
const prepare = pinned(decl(pipeline, "prepare"), "5f1e9c8e6202dd60b3c4f32a418190669486e96754f1c9cc005e302b9a94486d");
const service = pinned(decl(pipeline, "serviceAsk"), "2d5dee1f5c67c96a84087a934e91c0941a6d5541e23ed9f0c1caec23dd76c997");
const guards = pinned(decl(read("index.ts"), "checkGuards"), "970e1c459e24aca3d93e61928eee6fdd53356456ba6224d311ca8408d47261dd");
const dispatch = pinned(decl(pipeline, "dispatch"), "082ba9709117bcf81abdaa0269e0ee4cae4c6ea74c222bfd91435849280fbe69");
const body = pinned(decl(pipeline, "dispatchToolBody"), "531db6ec8d49cadf9b82f1769c517288048c1dd5e64dd9c1293acaba24ca3182");
const start = pinned(decl(read("batch.ts"), "startCall"), "53d989acde1648dd10349eea72178105991d7dfd207c50aa8bb8c183b0fe6f98");
const sw = only(service, ts.isSwitchStatement);
const field = (obj, key) => obj.properties.find(p => p.name.getText() === key).initializer;
const allowed = sw.caseBlock.clauses.filter(ts.isCaseClause).filter(c => {
  const d = field(c.statements[0].expression, "decision");
  return ts.isObjectLiteralExpression(d) && field(d, "kind").text === "allow";
}).map(c => "answer === " + c.expression.getText());
const noChannel = service.body.statements.filter(ts.isIfStatement).map(x => {
  if (x.expression.getText() === "approval === undefined") return "!channel";
  if (x.expression.getText() === "exec.agent === undefined") return "!agent";
  throw Error("unexpected serviceAsk guard");
});
const denied = only(guards, ts.isIfStatement);
if (denied.expression.getText() !== "denial !== undefined") throw Error("unexpected guard return");
const tryPrepare = only(prepare, ts.isTryStatement).tryBlock;
const early = tryPrepare.statements.filter(ts.isIfStatement);
const sourceCond = new Map([
  ["this.callerCancelled(exec) && askResolution.approvalCancelled", "cancelWhileAsking"],
  ["decision.kind === 'cancel'", "decision === 'cancel'"],
  ["denial !== undefined", "denied"],
  ["this.callerCancelled(exec)", "cancelBeforeDispatch"],
]);
const statements = [];
for (const st of tryPrepare.statements) {
  if (early.includes(st)) {
    const cond = sourceCond.get(st.expression.getText());
    if (!cond || field(only(st.thenStatement, ts.isReturnStatement).expression, "kind").text !== "post-result")
      throw Error("unexpected preparation exit");
    statements.push("  if (" + cond + ") return false;");
  } else if (ts.isVariableStatement(st) && st.declarationList.declarations[0].name.getText() === "denial") {
    const choose = st.declarationList.declarations[0].initializer.condition.getText().replace("decision.kind", "decision");
    statements.push("  const denied = " + choose + " ? guards.includes(true) : true;");
  } else if (ts.isReturnStatement(st)) {
    const kind = field(st.expression, "kind").text;
    const sched = only(start, ts.isSwitchStatement);
    const slot = sched.caseBlock.clauses.find(c => c.expression?.text === kind);
    only(slot, n => ts.isCallExpression(n) && n.expression.getText() === "pipeline.dispatch");
    statements.push("  return true;");
  }
}
only(dispatch, n => ts.isCallExpression(n) && n.expression.getText() === "this.dispatchToolBody");
only(body, n => ts.isCallExpression(n) && n.expression.getText() === "tool.execute");
const guarded = body.body.statements.find(st => ts.isIfStatement(st) && st.expression.getText() === "isAborted(signal)");
const missing = only(body, n => ts.isIfStatement(n) && n.expression.getText() === "!tool");
if (!guarded || !ts.isThrowStatement(missing.thenStatement)) throw Error("unexpected body entry");
fs.writeFileSync(path.join(output, "GateProgram.ts"), [
 "function approve(channel: boolean, agent: boolean, answer: string): boolean {",
 ...noChannel.map(c => "  if (" + c + ") return false;"),
 "  return " + allowed.join(" || ") + ";", "}",
 "function prepareSlot(ready: boolean, cancelAtEntry: boolean, decision: string, cancelWhileAsking: boolean, guards: boolean[], cancelBeforeDispatch: boolean): boolean {",
 "  if (!ready || cancelAtEntry) return false;", ...statements, "}",
 "function enterBody(delegated: boolean, aborted: boolean, found: boolean): boolean {",
 "  if (!delegated || aborted) return false;", "  return found;", "}", ""
].join("\n"));
