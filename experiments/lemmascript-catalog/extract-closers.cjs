// Membership of one tracked approval in pendingApprovals and the two policies
// for emitting synthetic rows. ToolCallRecovery.results only emits tool/result.
const fs = require("node:fs"), path = require("node:path"), cp = require("node:child_process");
const [compiler, upstream, out] = process.argv.slice(2);
const {ts, parse, decl, only, pinned} = require("./source.cjs")(compiler);
const file = "packages/core/session/src/repair.ts";
const rev = fs.readFileSync(path.join(__dirname, "../../evidence/baseline/original.rev"), "utf8").trim();
const old = parse(cp.execFileSync("git", ["-C",upstream,"show",rev+":"+file], {encoding:"utf8"}));
const fixed = parse(fs.readFileSync(path.join(upstream, file), "utf8"));
const lines = [];
function emitted(tree, hash, variant) {
  const body = pinned(decl(tree, "openTurnClosers"), hash);
  pinned(only(tree, n => ts.isMethodDeclaration(n) && n.name.getText() === "results"),
    "e4e95c7f7ab319b2dd1aa4e5801e1e910d6addbfac731c51c6a3b21b5d0e81ad");
  const branches = new Map();
  function visit(n) {
    if (ts.isCallExpression(n) && n.expression.getText() === "closers.push") {
      const props = n.arguments[0].properties;
      const tag = props.find(p => p.name.getText() === "type").initializer.text;
      if (tag === "approval/decided" || tag === "agent/inbox/spliced") {
        let branch = n.parent;
        while (branch !== body && !ts.isIfStatement(branch)) branch = branch.parent;
        if (branch === body) throw Error("expected cause guard");
        const predicate = branch.expression.getText().replace("cause.kind", "cause");
        if (tag === "approval/decided") {
          const data = props.find(p => p.name.getText() === "data").initializer;
          if (data.properties.find(p => p.name.getText() === "outcome").initializer.text !== "cancelled")
            throw Error("review cold decision");
        }
        branches.set(tag,predicate);
      }
    }
    ts.forEachChild(n, visit);
  }
  visit(body);
  for (const [tag, key] of [["approval/decided","Cancels"],["agent/inbox/spliced","Restores"]])
    lines.push("function " + variant + key + (branches.has(tag) ? "(open: boolean, cause: string)" : "()") + ": boolean { return " +
      (branches.has(tag) ? "open && (" + branches.get(tag) + ")" : "false") + "; }");
  return body;
}
emitted(old,"a80030d9e14fe0b6588346fa6f85223244ae3031850d348aa7b71b66cd33aa43","old");
const body = emitted(fixed,"8ce0ce63e87f9d430f1d2c16a21480a130300891c5d3a2c1ac03ff77dd6f3bee","fixed");
lines.push("function pendingAsk(prior: boolean, tag: string, open: boolean, same: boolean): boolean {");
for (const c of only(body, ts.isSwitchStatement).caseBlock.clauses) {
  if (!ts.isCaseClause(c)) continue;
  const operations = c.statements.map(s => s.getText()).join(" ");
  let value;
  if (operations.includes("pendingApprovals.clear()")) value = "false";
  if (operations.includes("pendingApprovals.add(event.data.id)")) value = "(open && same) || prior";
  if (operations.includes("pendingApprovals.delete(event.data.id)")) value = "!same && prior";
  if (value) lines.push("  if (tag === " + c.expression.getText() + ") return " + value + ";");
}
lines.push("  return prior;", "}", "");
// Preserve the turn cursor, early return and *last* appended record. All
// earlier generated rows can vary arbitrarily in the idempotence proof.
const cursor = [];
for (const c of only(body, ts.isSwitchStatement).caseBlock.clauses) {
  if (!ts.isCaseClause(c)) continue;
  for (const statement of c.statements) {
    if (!ts.isExpressionStatement(statement) || !ts.isBinaryExpression(statement.expression) ||
        statement.expression.left.getText() !== "openTurn") continue;
    const rhs = statement.expression.right.getText();
    if (!["null", "event.data.turn"].includes(rhs)) throw Error("unknown turn transition");
    cursor.push("  if (tag === " + c.expression.getText() + ") return " + (rhs !== "null") + ";");
  }
}
const finalPush = body.body.statements.at(-2).expression;
if (finalPush.expression.getText() !== "closers.push" ||
    body.body.statements.at(-1).expression.getText() !== "closers") throw Error("unexpected closer exit");
const closed = body.body.statements.find(n => ts.isIfStatement(n) && n.expression.getText().includes("last === undefined"));
if (closed.thenStatement.expression.getText() !== "[]") throw Error("expected empty closed log");
const lastTag = finalPush.arguments[0].properties.find(p => p.name.getText() === "type").initializer.getText();
lines.push("function turnCursor(prior: boolean, tag: string): boolean {", ...cursor, "  return prior;", "}",
  "function skipClosers(open: boolean, last: boolean): boolean { return " +
    closed.expression.getText().replace("openTurn === null","!open").replace("last === undefined","!last") + "; }",
  "function terminalTag(): string { return " + lastTag + "; }", "");
const results = only(fixed, n => ts.isMethodDeclaration(n) && n.name.getText() === "results");
const error = only(results, n => ts.isPropertyAssignment(n) && n.name.getText() === "error").initializer;
function errorCode(object) {
  const constant = object.properties.find(p => p.name.getText() === "code").initializer.getText();
  return decl(fixed, constant).initializer.getText();
}
lines.push("function repairCode(started: boolean): string { return " + error.condition.getText() + " ? " +
  errorCode(error.whenTrue) + " : " + errorCode(error.whenFalse) + "; }", "");
// A fresh ordinary input in this session, with rpcId, first inserted after
// the inherited prefix. Track membership of this ID in the receipts Set.
const commands = parse(fs.readFileSync(path.join(upstream,"packages/api/session-controller/src/commands.ts"), "utf8"));
const lookup = pinned(decl(commands,"hasPromptRequest"), "d21d8cb823070ae07ab82971bd9d300c210c095a0fed7f64c2d4daed3b51bbff");
const prompt = pinned(decl(commands,"prompt"), "d077d392bb7fcb244a295edf8382fa67f6b13f34540c158e441af8aca8f8359c");
const add = only(lookup, n => ts.isIfStatement(n) && n.thenStatement.getText() === "receipts.requests.add(source.rpcId)");
const condition = add.expression.getText().replaceAll("source.kind", "kind").replace("'rpcId' in source", "hasId");
const early = prompt.body.statements.find(s => ts.isIfStatement(s) &&
  s.expression.getText() === "this.hasPromptRequest(agent.session, request.requestId)");
if (early?.thenStatement.getText() !== "return { accepted: true }") throw Error("changed duplicate acknowledgment");
lines.push("function receiptKind(kind: string, hasId: boolean): boolean { return " + condition + "; }",
  "function retryEnqueues(seen: boolean): boolean { if (seen) return false; return true; }", "");
fs.writeFileSync(path.join(out,"CloserProgram.ts"),lines.join("\n"));
