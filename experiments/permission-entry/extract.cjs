// Source-pinned slices for a single scheduler occurrence. Data unrelated to
// control flow (payloads, logging, timestamps) is erased.
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const assert = require("node:assert/strict");
const [lsc, piFile, dsh, out] = process.argv.slice(2);
const {ts, parse, only, decl} = require("../lemmascript-catalog/source.cjs")(lsc);
function read(file, hash) {
  const bytes = fs.readFileSync(file);
  assert.equal(createHash("sha256").update(bytes).digest("hex"), hash, "review changed source: " + file);
  return parse(bytes.toString());
}
const pi = read(piFile, "a2c7dc92644bae8655a263e1f5b6ecca6a0d3057002f978e709ed27ec8dd5a92");
const dir = path.join(dsh, "packages/core/tools/src");
const batch = read(path.join(dir, "batch.ts"), "5451e17f844cea8a56b8bf6dfadbf357d3081c4796d0b1046b761a82e4d8e355");
const pipeline = read(path.join(dir, "pipeline.ts"), "9ae322a5771cac6f5badad9b66d02b157543659858df630bfb0fb4236ad4667e");
const lines = [];
const call = (node, name) => only(node, n => ts.isCallExpression(n) && n.expression.getText() === name);
const kind = ret => ret.expression.properties.find(p => p.name.getText() === "kind").initializer.getText();
const tag = branch => kind(only(branch, ts.isReturnStatement));
const test = (root, text) => only(root, n => ts.isIfStatement(n) && n.expression.getText() === text);
function fn(name, params, result, body) {
  lines.push("function " + name + "(" + params + "): " + result + " {", ...body.map(line => "  " + line), "}", "");
}

// Start just after the awaited callback returned. Read both immediate tags
// and the success tag from their actual return statements.
const prep = decl(pi, "prepareToolCall");
const hook = test(prep, "config.beforeToolCall");
const after = hook.thenStatement.statements;
assert.equal(after.length, 3);
call(after[0], "config.beforeToolCall");
const names = {"signal?.aborted": "aborted", "beforeResult?.block": "blocked"};
const afterLines = after.slice(1).map(branch => {
  const flag = names[branch.expression.getText()];
  assert.ok(flag);
  return "if (" + flag + ") return " + tag(branch.thenStatement) + ";";
});
const finish = hook.parent.statements.at(-1);
fn("piAfterHook", "blocked: boolean, aborted: boolean", "string",
  [...afterLines, "return " + kind(finish) + ";"]);
const catcher = only(prep, ts.isCatchClause);
fn("piFailure", "", "string", ["return " + tag(catcher.block) + ";"]);

// Extract which arm can reach the one actual invocation for this occurrence.
// Each recognizer checks the corresponding structured exit (else / continue / return).
for (const [method, mode] of [["executeToolCallsSequential","serial"],["executeToolCallsParallel","parallel"],["runToolCall","direct"]]) {
  const root = decl(pi, method);
  const prepared = decl(root, "preparation");
  call(prepared, "prepareToolCall");
  const condition = test(root, 'preparation.kind === "immediate"');
  const body = call(root, "executePreparedToolCall");
  assert.equal(body.arguments[0].getText(), "preparation");
  const contains = (parent, child) => parent.pos <= child.pos && child.end <= parent.end;
  assert.ok(prepared.end <= condition.pos);
  const predicate = condition.expression.getText().replace("preparation.kind","kind");
  let extra = "";
  if (mode === "serial") {
    assert.ok(contains(condition.elseStatement, body));
  } else {
    assert.ok(condition.end <= body.pos);
    const terminal = condition.thenStatement.statements.at(-1);
    assert.ok(mode === "parallel" ? ts.isContinueStatement(terminal) : ts.isReturnStatement(terminal));
    if (mode === "parallel") {
      const job = only(root, n => ts.isArrowFunction(n) && contains(n, body));
      const cancelled = test(job, "signal?.aborted");
      assert.ok(cancelled.end <= body.pos && ts.isReturnStatement(cancelled.thenStatement.statements.at(-1)));
      assert.equal(job.parent.expression.getText(), "finalizedCalls.push");
      assert.ok(call(root, "Promise.all").getText().includes('typeof entry === "function" ? entry() : Promise.resolve(entry)'));
      extra = "if (aborted) return false;";
    }
  }
  fn("pi" + mode[0].toUpperCase() + mode.slice(1), "kind: string" + (extra ? ", aborted: boolean" : ""), "boolean",
    ["if (" + predicate + ") return false;", ...(extra ? [extra] : []), "return true;"]);
}
call(decl(pi, "executePreparedToolCall"), "prepared.tool.execute");
call(decl(pi, "executeToolCalls"), "executeToolCallsSequential");
call(decl(pi, "executeToolCalls"), "executeToolCallsParallel");

// DSH's effective decision is taken after resolving ask. Follow every
// remaining branch of prepare, including the exception handler's return.
const dprep = decl(pipeline, "prepare");
const tr = only(dprep, ts.isTryStatement);
const stmts = tr.tryBlock.statements;
const resolution = decl(dprep, "askResolution").initializer;
assert.equal(resolution.whenTrue.getText(), "await this.serviceAsk(exec, gate)");
const fallback = resolution.whenFalse.properties.find(p => p.name.getText() === "decision");
assert.equal(fallback.initializer.getText(), "gate");
fn("dshEffective", "gate: string, approvalDecision: string", "string",
  ["return " + resolution.condition.getText().replace("gate.kind","gate") + " ? approvalDecision : gate;"]);
const choice = decl(dprep, "denial").initializer;
assert.equal(choice.whenTrue.getText(), "this.tools.checkGuards(exec)");
assert.equal(choice.whenFalse.getText(), "decision");
const dshConditions = {
  "this.callerCancelled(exec) && askResolution.approvalCancelled": "cancelledAsk",
  "decision.kind === 'cancel'": "decision === 'cancel'",
  "denial !== undefined": "denied",
  "this.callerCancelled(exec)": "cancelledLate",
};
const index = stmts.findIndex(s => s.getText() === "const { decision } = askResolution");
assert.ok(index >= 0);
const statements = stmts.slice(index + 1).map(st => {
  if (ts.isIfStatement(st)) {
    const cond = dshConditions[st.expression.getText()];
    assert.ok(cond);
    return "if (" + cond + ") return " + tag(st.thenStatement) + ";";
  }
  if (ts.isReturnStatement(st)) return "return " + kind(st) + ";";
  assert.equal(st.declarationList.declarations[0].initializer, choice);
  return "const denied = " + choice.condition.getText().replace("decision.kind","decision") + " ? guardDenied : true;";
});
fn("dshPrepare", "decision: string, guardDenied: boolean, cancelledAsk: boolean, cancelledLate: boolean",
  "string", statements);
fn("dshFailure", "", "string", ["return " + tag(tr.catchClause.block) + ";"]);
const start = decl(batch, "startCall");
call(start, "pipeline.prepare");
const sw = only(start, ts.isSwitchStatement);
assert.equal(sw.expression.getText(), "prepared.kind");
const dispatch = call(start, "pipeline.dispatch");
assert.equal(dispatch.arguments[0].getText(), "prepared.exec");
const arm = only(sw, n => ts.isCaseClause(n) && n.pos < dispatch.pos && dispatch.end <= n.end);
assert.equal(sw.caseBlock.clauses[0], arm); // no earlier case falls through into dispatch
fn("dshDispatch", "kind: string", "boolean", ["return kind === " + arm.expression.getText() + ";"]);
const wrapperBody = call(decl(pipeline, "dispatch"), "this.dispatchToolBody");
assert.ok(ts.isArrowFunction(wrapperBody.parent));
assert.equal(wrapperBody.parent.parent.expression.getText(), "this.ctx.waterfall");
const native = decl(pipeline, "dispatchToolBody");
const enter = call(native, "tool.execute");
const cancelled = test(native, "isAborted(signal)");
const missing = test(native, "!tool");
assert.ok(cancelled.end <= enter.pos && missing.end <= enter.pos);
only(cancelled.thenStatement, ts.isReturnStatement);
assert.ok(ts.isThrowStatement(missing.thenStatement));
fn("dshNativeBody", "delegated: boolean, aborted: boolean, found: boolean", "boolean",
  ["if (!delegated) return false;", "if (aborted) return false;", "return found;"]);
fs.writeFileSync(path.join(out,"PermissionProgram.ts"), lines.join("\n"));
