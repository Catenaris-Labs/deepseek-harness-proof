// Isolate the decision expressions from the pinned methods; the async effects
// (register, publish, settle, catch and finally) have separate Lean transitions.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const f = require("./source-fixture.cjs")(compiler, pi);
const owner = only(
  f.file("coding-agent/src/core/auth-storage.ts"),
  (n) => ts.isClassDeclaration(n) && n.name?.text === "AuthStorage",
);
const body = pinned(
  decl(owner, "readLatestData"),
  "b6326c2178bcd73f0ad4a81c2067eb9a4c32573d0f4906af0a90c39f0d4bf9fb",
);
for (const [name, hash] of [
  ["parseStorageData", "8f0615b6945315755c347097e86fa1b025e9927d1e822ceaf03d4d4f49ea2446"],
  ["reloadFromStorageAsync", "2990ccd62d655cc5426e8bb16d9f2f228b268311199659532cefeb09028e8a1e"],
  ["updateReadState", "f2c8d63d4049c9c0f5f92bf4d62ba68e9f654778dddd0442654e5d1314f82392"],
])
  pinned(decl(owner, name), hash);
const predicates = [];
function expression(name, expr, atoms) {
  const used = new Set();
  function lower(n) {
    if (Object.hasOwn(atoms, n.getText())) {
      const arg = atoms[n.getText()];
      used.add(arg);
      return "(.value " + arg + ")";
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
      return "(.both " + lower(n.left) + " " + lower(n.right) + ")";
    if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.ExclamationToken)
      return "(.neg " + lower(n.operand) + ")";
    throw Error("Unsupported reload condition " + n.getText());
  }
  const term = lower(expr);
  assert.equal(used.size, Object.keys(atoms).length);
  predicates.push(
    "def " + name + " (" + Object.values(atoms).join(" ") + " : Bool) : Bool := (" + term + " : Expr Bool).eval",
  );
}
const branch = (part) =>
  only(body, (n) => ts.isIfStatement(n) && n.expression.getText().includes(part)).expression;
expression("direct", branch("!this.authPath"), { "this.authPath": "hasPath" });
expression("hit", branch("revision !== undefined"), {
  "revision !== undefined": "defined",
  "revision === this.readState.revision": "equal",
});
expression("start", branch("!this.readState.reload"), { "this.readState.reload": "active" });
expression("stop", branch("reload.readers === 0"), {
  "reload.readers === 0": "last",
  "this.readState.reload === reload": "same",
});
const callback = only(body, (n) => ts.isCallExpression(n) && n.expression.getText() === "reload.promise.then");
assert.equal(callback.arguments.length, 2);
for (const [i, handler] of [...callback.arguments].entries()) {
  const test = only(handler, ts.isIfStatement);
  assert.equal(test.thenStatement.getText(), "this.readState.reload = undefined;");
  expression(i === 0 ? "afterSuccess" : "afterFailure", test.expression, {
    "this.readState.reload === reload": "same",
  });
}
// Both rejection handlers read this.readState.data at catch time.
for (const [name, local] of [
  ["fileFallback", "result"],
  ["directFallback", "reload"],
]) {
  const conditional = only(
    body,
    (n) => ts.isConditionalExpression(n) && n.whenFalse.getText().includes(local + ".catch("),
  );
  assert.equal(conditional.condition.getText(), "options?.signal");
  function fallback(arm) {
    const node = ts.isAwaitExpression(arm) ? arm.expression : arm;
    if (ts.isIdentifier(node) && node.text === local) return "false";
    assert.ok(
      ts.isCallExpression(node) && node.expression.getText() === local + ".catch" && node.arguments.length === 1,
    );
    const fn = node.arguments[0];
    assert.ok(ts.isArrowFunction(fn) && fn.parameters.length === 0);
    assert.equal(fn.body.getText(), "this.readState.data");
    return "true";
  }
  predicates.push(
    "def " +
      name +
      " (signal : Bool) : Bool := if signal then " +
      fallback(conditional.whenTrue) +
      " else " +
      fallback(conditional.whenFalse),
  );
}
const backend = only(
  f.file("coding-agent/src/core/auth-storage.ts"),
  (n) => ts.isClassDeclaration(n) && n.name?.text === "FileAuthStorageBackend",
);
const lock = pinned(
  decl(backend, "withLockAsync"),
  "925b3ad835d3b2d48636fb92f589d99c0851b36ed90beb67bd40db094db35416",
);
const reload = decl(owner, "reloadFromStorageAsync");
const returned = only(reload, ts.isObjectLiteralExpression);
assert.deepEqual(
  returned.properties.map((x) => x.name.getText()),
  ["result"],
);
const block = lock.body.statements.at(-1);
assert.ok(ts.isTryStatement(block) && block.finallyBlock && !block.catchClause);
let segment = 0,
  sig = 0,
  integrity = 0;
const gates = [[], [], []];
function scan(s) {
  const code = s.getText();
  if (code === "options?.signal?.throwIfAborted();") gates[segment].push(".signal " + sig++);
  else if (code === "throwIfCompromised();") gates[segment].push(".integrity " + integrity++);
  else if (code === "this.ensureParentDir();") gates[segment].push(".parent");
  else if (code === "this.ensureFileExists();") gates[segment].push(".file");
  else if (code.startsWith("release = await this.acquireLockAsync(")) {
    assert.equal(segment, 0);
    gates[segment++].push(".acquire");
  } else if (
    code === 'const current = existsSync(this.authPath) ? readFileSync(this.authPath, "utf-8") : undefined;'
  )
    gates[segment].push(".read");
  else if (code === "const { result, next } = await fn(current);") {
    assert.equal(segment, 1);
    segment++;
  } else if (ts.isIfStatement(s) && s.expression.getText() === "next !== undefined") {
    assert.equal(
      s.thenStatement.statements[0].getText(),
      "writeFileSync(this.authPath, next, AUTH_FILE_WRITE_OPTIONS);",
    );
  } else if (code !== "return result;") throw Error("Unsupported async lock step: " + code);
}
lock.body.statements.slice(0, 3).forEach(scan);
block.tryBlock.statements.forEach(scan);
assert.equal(segment, 2);
predicates.push(
  "inductive Gate where | signal (index : Nat) | parent | file | acquire | integrity (index : Nat) | read deriving BEq, Repr",
);
for (const [i, name] of ["acquisition", "beforeCallback", "afterCallback"].entries())
  predicates.push("def " + name + " : List Gate := [" + gates[i].join(", ") + "]");
fs.writeFileSync(
  path.join(out, "PiSharedPredicates.lean"),
  [
    "import ProjectionExpr",
    "namespace HarnessSecurity.PiShared.Predicates",
    "open Projection",
    ...predicates,
    "end HarnessSecurity.PiShared.Predicates",
    "",
  ].join("\n"),
);
