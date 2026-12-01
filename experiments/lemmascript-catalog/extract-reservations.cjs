// Lower the synchronous accounting on either side of the actual awaited callback.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, upstream, output] = process.argv.slice(2);
const {ts, parse, only} = require("./source.cjs")(compiler);
const tree = parse(fs.readFileSync(path.join(upstream, "packages/ptc-runtime/ptc-runtime-node/src/worker.ts"), "utf8"));
const invoke = only(tree, n => ts.isPropertyAssignment(n) && n.name.getText() === "invoke" &&
  ts.isArrowFunction(n.initializer) && n.initializer.body.getText().includes("pending binding calls exceed"));
const statements = invoke.initializer.body.statements;
const check = statements.findIndex(n => ts.isIfStatement(n) &&
  n.thenStatement.getText().includes("refuse('pending binding calls exceed configured limits')"));
if (check < 0 || !ts.isTryStatement(statements[check + 4])) throw Error("unrecognized admission and settlement");
const work = statements[check + 4];
if (!work.tryBlock.getText().includes("value = await evaluation.invoke(fn, args)") ||
    work.finallyBlock.statements.length !== 2) throw Error("unexpected callback settlement");
const names = {"evaluation.pendingBytes": "used", "evaluation.pending": "count",
  "this.config.maxMessageBytes": "limit", "this.config.maxPendingCalls": "cap"};
function translate(text) {
  for (const [from, to] of Object.entries(names)) text = text.replaceAll(from, to);
  return text;
}
function delta(statement, variable, name) {
  const expr = statement.expression;
  if (!expr || !ts.isBinaryExpression(expr) || translate(expr.left.getText()) !== variable ||
      !["+=", "-="].includes(expr.operatorToken.getText())) throw Error("unexpected counter update");
  const term = expr.right.getText();
  if (term !== "1" && term !== "bytes") throw Error("unexpected accounting unit");
  const params = variable + ": number" + (term === "bytes" ? ", bytes: number" : "");
  return "function " + name + "(" + params + "): number { return " +
    variable + " " + expr.operatorToken.getText()[0] + " " + term + "; }";
}
fs.writeFileSync(path.join(output,"ReservationProgram.ts"), [
 "function refuseBudget(count: number, cap: number, used: number, bytes: number, limit: number): boolean {",
 "  return " + translate(statements[check].expression.getText()) + ";", "}",
 delta(statements[check+1], "count", "incCount"), delta(statements[check+2], "used", "incUsed"),
 delta(work.finallyBlock.statements[0], "count", "decCount"), delta(work.finallyBlock.statements[1], "used", "decUsed"), ""
].join("\n"));
