const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, decl, only, pinned, fingerprint } =
  require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, root);
const tree = (n) => file("coding-agent/src/" + n + ".ts");
const branch = only(
  tree("main"),
  (n) => ts.isIfStatement(n) && n.expression.getText() === "parsed.apiKey",
);
assert.equal(
  fingerprint(branch),
  "9a231480a4946db9007f6ccff0e902b490d282f54513100f6b80f7c687e72c10",
);
const guard = branch.thenStatement.statements[0];
assert.equal(guard.expression.getText(), "!sessionOptions.model");
assert.equal(
  guard.elseStatement.statements[0].expression.expression.getText(),
  "modelRuntime.setRuntimeApiKey(sessionOptions.model.provider, parsed.apiKey)",
);
const overlay = pinned(
  only(tree("core/runtime-credentials"), ts.isClassDeclaration),
  "56de32a7e5707b95f37191cfa76a2b8ac928ba7bb4f72156b63ac007ccf0c4ad",
);
const read = decl(overlay, "read");
const choose = read.body.statements.at(-1).expression;
assert.equal(choose.condition.getText(), "override");
assert.equal(
  choose.whenFalse.getText(),
  "this.store.read(providerId, options)",
);
assert.equal(choose.whenTrue.properties[1].initializer.getText(), "override");
const runtime = tree("core/model-runtime");
for (const [name, hash] of Object.entries({
  enqueueCredentialOperation:
    "a5d75a6fe9addf8744eafbfc057bd13e336326fb5cb4d8074aedd91847624ac8",
  synchronizeCredentialState:
    "834a79d58d48be885fad40890a250fc08c1de2661fc1fa02d14c8c8e5a327df9",
  setRuntimeApiKey:
    "ee77f911c7ae1343b8d3eb548f2d77a8fee1047854f382888bbbc9d6a54d148e",
  removeRuntimeApiKey:
    "e90b8669ed5bf53e6d98ca6c3676eb66ee3f8d476c2a67b954346f2f086abc35",
}))
  pinned(decl(runtime, name), hash);
assert.equal(
  decl(overlay, "delete").body.statements[1].getText(),
  "await this.store.delete(providerId, options);",
);
function condition(expr) {
  if (
    ts.isPrefixUnaryExpression(expr) &&
    expr.operator === ts.SyntaxKind.ExclamationToken
  )
    return "!" + condition(expr.operand);
  const name = {
    "parsed.apiKey": "hasKey",
    "sessionOptions.model": "hasModel",
    override: "value !== ''",
  }[expr.getText()];
  assert.ok(name, "unhandled condition " + expr.getText());
  return name;
}
function lower(stmt) {
  if (ts.isBlock(stmt))
    return "{ " + stmt.statements.map(lower).join(" ") + " }";
  if (ts.isIfStatement(stmt))
    return (
      "if (" +
      condition(stmt.expression) +
      ") " +
      lower(stmt.thenStatement) +
      (stmt.elseStatement ? " else " + lower(stmt.elseStatement) : "")
    );
  assert.ok(ts.isExpressionStatement(stmt));
  const call = ts.isAwaitExpression(stmt.expression)
    ? stmt.expression.expression
    : stmt.expression;
  const effect = {
    "diagnostics.push": "diagnostic",
    "modelRuntime.setRuntimeApiKey": "set",
  }[call.expression.getText()];
  assert.ok(effect);
  return "return " + JSON.stringify(effect) + ";";
}
const code = [
  "function overlayCli(hasKey: boolean, hasModel: boolean): string {",
  lower(branch),
  "return 'skip'; }",
  "function overlayRead(value: string): boolean { return " +
    condition(choose.condition) +
    "; }",
];
fs.writeFileSync(path.join(out, "PiOverlayProgram.ts"), code.join("\n") + "\n");
