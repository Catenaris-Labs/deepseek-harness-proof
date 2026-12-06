const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const fixture = require("./source-fixture.cjs")(compiler, pi);
const read = pinned(
  decl(fixture.file("coding-agent/src/utils/paths.ts"), "getFileRevision"),
  "8ed9d5fede29b4485f74bb934d1a0396ab14773f9f26e97475bf5c4d651b5cb6",
);
const auth = only(
  fixture.file("coding-agent/src/core/auth-storage.ts"),
  (n) => ts.isClassDeclaration(n) && n.name?.text === "AuthStorage",
);
const factory = pinned(
  only(auth, (n) => ts.isMethodDeclaration(n) && n.name.text === "create"),
  "e7e69dadb781762ec4cd259522aa81fbba04baf02f3ad1b2070f1127b998ff1c",
);
assert.equal(
  factory.body.statements[0].declarationList.declarations[0].initializer.getText(),
  "normalizePath(authPath)",
);
assert.equal(
  factory.body.statements[1].expression.getText(),
  "new AuthStorage(new FileAuthStorageBackend(normalizedAuthPath), normalizedAuthPath)",
);
const ctor = pinned(
  only(auth, ts.isConstructorDeclaration),
  "376622b8a9dee76845e009f7ca1c8eb371d5b34170be8752805dd7d8ddbd1dd7",
);
pinned(
  only(auth, (n) => ts.isMethodDeclaration(n) && n.name.text === "reload"),
  "09c94326adb45a2bca6722d3f06c144e7f02b630da40cc4a085d5bc974f36dc4",
);
const branch = read.body.statements[0];
const [stat, ret] = branch.tryBlock.statements;
assert.equal(stat.declarationList.declarations[0].initializer.getText(), "statSync(path, { bigint: true })");
assert.equal(branch.catchClause.block.statements[0].expression.getText(), "undefined");
const template = ret.expression;
assert.ok(ts.isTemplateExpression(template));
const pieces = [JSON.stringify(template.head.text)];
for (const span of template.templateSpans) {
  const field = span.expression;
  assert.ok(ts.isPropertyAccessExpression(field) && field.expression.getText() === "stats");
  pieces.push("(toString m." + field.name.text + ")", JSON.stringify(span.literal.text));
}
function guard(node, atoms) {
  if (Object.hasOwn(atoms, node.getText())) return "(.value " + atoms[node.getText()] + ")";
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
    return "(.both " + guard(node.left, atoms) + " " + guard(node.right, atoms) + ")";
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken)
    return "(.neg " + guard(node.operand, atoms) + ")";
  throw Error("Unsupported storage constructor condition: " + node.getText());
}
const reuse = only(ctor, ts.isConditionalExpression);
assert.equal(reuse.whenTrue.getText(), "sharedAuthFileReadState.readState");
assert.equal(reuse.whenFalse.getText(), "{ data: {} }");
const claim = ctor.body.statements[3];
assert.equal(
  claim.thenStatement.statements[0].expression.right.getText(),
  "{ authPath, readState: this.readState }",
);
const inner = ctor.body.statements[4].thenStatement.statements[1];
const defs = [
  "def token (m : FileReport.Metadata) : String := " + pieces.join(" ++ "),
  "def preferShared (path same : Bool) := (" +
    guard(reuse.condition, { authPath: "path", "sharedAuthFileReadState?.authPath === authPath": "same" }) +
    " : Expr Bool).eval",
  "def claimFirst (path present : Bool) := (" +
    guard(claim.expression, { authPath: "path", sharedAuthFileReadState: "present" }) +
    " : Expr Bool).eval",
  "def revisionMatches (defined equal : Bool) := (" +
    guard(inner.expression, {
      "revision !== undefined": "defined",
      "revision === this.readState.revision": "equal",
    }) +
    " : Expr Bool).eval",
];
fs.writeFileSync(
  path.join(out, "PiRevisionSource.lean"),
  [
    "import FileReport",
    "import ProjectionExpr",
    "namespace HarnessSecurity.PiRevision.Source",
    "open Projection",
    ...defs,
    "end HarnessSecurity.PiRevision.Source",
    "",
  ].join("\n"),
);
