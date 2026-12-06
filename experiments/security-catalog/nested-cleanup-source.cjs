// Extract the shape classifier and the order in which Cordis retains and runs callbacks.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, root);
const tree = file("../vendor/cordis/src/fiber.ts");
const member = (name, hash) =>
  pinned(
    only(
      tree,
      (n) => (ts.isMethodDeclaration(n) || ts.isFunctionDeclaration(n)) && n.name?.text === name && n.body,
    ),
    hash,
  );
const execute = member("_execute", "67a875bcbd9e5a39fa216da80866c6fd1c70a9db952eb2f553c5b1685904e406");
const effect = member("effect", "c159e1507da61ad89762cf00135d1af83e755f1fa6b537a1f03fae779f3be240");
const invoke = member("runDisposable", "5393104ba8ad35106178ee83ef20f2ee02a7984db5ccae37cd8fea386ad62b59");
const atom = new Map([
  ["typeof effect === 'function'", ["callable", "callback"]],
  ["isNullable(effect)", ["absent", "empty"]],
  ["!isObject(effect)", ["!objectLike", "invalid"]],
  ["'then' in effect", ["hasThen", "promise"]],
  ["Symbol.iterator in effect", ["iterable", "iterator"]],
  ["Symbol.asyncIterator in effect", ["asyncIterable", "asyncIterator"]],
]);
let branch = only(
  execute,
  (n) => ts.isIfStatement(n) && n.expression.getText() === "typeof effect === 'function'",
);
const body = [];
while (branch && ts.isIfStatement(branch)) {
  const [pred, result] = atom.get(branch.expression.getText());
  body.push("if (" + pred + ") return " + JSON.stringify(result) + ";");
  branch = branch.elseStatement;
}
assert.equal(body.length, 6);
assert.ok(ts.isThrowStatement(branch.statements[0]));
const exprs = effect.getText().replace(/\s+/g, "");
for (const snippet of [
  "disposables.push(dispose)this._disposables.delete(dispose)",
  "disposables.splice(0).reverse()",
  "task=task.then(()=>runDisposable(disposable))",
  "if(!runner.epoch)returnsetupFailed?inFlight:undefinedrunner.epoch=false",
  "removeWrapper=this._disposables.push(wrapper)",
  "effectInertia.set(wrapper,()=>inFlight)",
  "constdisposeAsync=()=>{if(!runner.epoch)returnrunner.epoch=falsereturnfinalizeDisposal(dispose)}",
  "wrapper.then=async(onFulfilled,onRejected)=>{returnPromise.resolve(task).then(()=>disposeAsync).then(onFulfilled,onRejected)",
])
  assert.ok(exprs.includes(snippet), snippet);
assert.equal(invoke.body.statements[1].expression.getText(), "effectInertia.get(dispose)?.() ?? result");
assert.equal(
  only(execute, (n) => ts.isCallExpression(n) && n.expression.getText() === "effect.then").arguments[0].getText(),
  "safeCollect",
);
const fileName = "NestedCleanupProgram.ts";
fs.writeFileSync(
  path.join(out, fileName),
  [
    "function nestedShape(callable: boolean, absent: boolean, objectLike: boolean, hasThen: boolean, iterable: boolean, asyncIterable: boolean): string {",
    ...body,
    'return "invalid";',
    "}",
  ].join("\n") + "\n",
);

// A spent wrapper returns undefined after successful setup. runDisposable's
// nullish fallback is relevant because only wrapper identities publish inFlight.
const fallback = invoke.body.statements[1].expression;
assert.ok(ts.isBinaryExpression(fallback) && fallback.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken);
assert.equal(invoke.body.statements[0].getText(), "const result = dispose()");
const finalize = only(effect, (n) => ts.isVariableDeclaration(n) && n.name.getText() === "finalizeDisposal")
  .initializer.body;
assert.ok(ts.isTryStatement(finalize.statements[1]));
assert.equal(finalize.statements[1].tryBlock.statements[0].getText(), "result = callback()");
const publication = finalize.statements[2];
assert.ok(ts.isIfStatement(publication));
assert.equal(publication.expression.getText(), "isObject(result) && 'then' in result");
assert.equal(publication.thenStatement.statements[1].getText(), "return inFlight = pending");
assert.ok(
  publication.thenStatement.statements[0].getText().includes("if (inFlight === pending) inFlight = undefined"),
);
const args = new Map([
  ["effectInertia.get(dispose)?.()", "hasPublishedTask"],
  ["result", "hasReturnedTask"],
]);
const left = args.get(fallback.left.getText()),
  right = args.get(fallback.right.getText());
assert.ok(left && right);
fs.writeFileSync(
  path.join(out, "SharedCleanupProgram.ts"),
  "function sharedTask(hasPublishedTask: boolean, hasReturnedTask: boolean): boolean {\n" +
    "  if (" +
    left +
    ") return true;\n  return " +
    right +
    ";\n}\n",
);
