// Adapt the four synchronous guards to LemmaScript. Set membership and the
// restrictable names returned by view are supplied by the caller.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, root);
const tool = file("core/tools/src/index.ts"),
  store = file("core/scope/src/store.ts");
function method(tree, owner, name, hash) {
  const cls = only(tree, (n) => ts.isClassDeclaration(n) && n.name?.text === owner);
  return pinned(
    only(cls, (n) => ts.isMethodDeclaration(n) && n.name.getText() === name),
    hash,
  );
}
const restrict = method(
  tool,
  "ToolsService",
  "restrict",
  "75e581bc4e07c2ddcac122b912f17bafaf762f85f79505b363ab7f282ba09f7d",
);
method(tool, "ToolsService", "resolve", "88334846ac19fbcf473fea4b499f386f388bdcfaf92d0fc29a1840fe185d1608");
method(tool, "ToolsService", "executable", "18360634c3c3e3f26d6d2f74276f527acce6de01774c6a212017841e74e1d6d4");
const view = method(
  tool,
  "ToolsService",
  "view",
  "2f7829d963d0dd74071fa896137ba3801d049a487a1c2db5d60caddf5804ebdf",
);
method(tool, "ToolLayer", "admits", "bea8146f3f14e20e7b5591845b2a0b1c1b4bc0761385665daccead56816f4a13");
method(store, "AnonymousEntries", "append", "3f86b44d41255085600fd491d99ddc9b1f5000c0e22d161292933f58a192807b");
method(store, "ScopedLayers", "effect", "690db5af9e617bfa0109db57dbb72930413316e268ef204a06beae0155cd4851");
const atoms = new Map([
  ["scope === undefined", "!hasScope"],
  ["allow === undefined", "!hasAllow"],
  ["deny === undefined", "!hasDeny"],
  ["[...allow ?? [], ...deny ?? []].includes(RUN_CODE_NAME)", "reserved"],
  ["unknown.length > 0", "unknown"],
]);
function lower(node) {
  if (atoms.has(node.getText())) return atoms.get(node.getText());
  if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
    return "(" + lower(node.left) + " && " + lower(node.right) + ")";
  throw Error("Unhandled restriction expression: " + node.getText());
}
// Project the names collected before admission. Map.set may replace the
// registration for a name but preserves membership.
const inherited = decl(view, "inherited").initializer;
assert.equal(inherited.getText(), "new Map(this.layers.global.tools.entries())");
const merge = view.body.statements[3],
  scan = view.body.statements[8];
assert.equal(merge.expression.getText(), "layers");
assert.equal(merge.statement.statements[0].expression.getText(), "layer === own");
assert.ok(ts.isContinueStatement(merge.statement.statements[0].thenStatement));
assert.equal(merge.statement.statements[1].expression.getText(), "layer.tools.entries()");
assert.equal(merge.statement.statements[1].statement.expression.getText(), "inherited.set(name, registration)");
assert.equal(scan.expression.getText(), "inherited");
assert.equal(scan.statement.statements[1].expression.getText(), "restrictableNames.add(name)");
assert.ok(ts.isIfStatement(scan.statement.statements[2]));
const codes = ["scope", "empty", "reserved", "unknown"];
const guards = restrict.body.statements.filter(ts.isIfStatement);
assert.equal(guards.length, codes.length);
assert.equal(decl(restrict, "known").initializer.getText(), "this.view(scope).restrictableNames");
assert.equal(
  decl(restrict, "unknown").initializer.getText(),
  "[...allow ?? [], ...deny ?? []].filter(name => !known.has(name))",
);
const reserved = decl(file("core/tools/src/contracts.ts"), "RUN_CODE_NAME").initializer.text;
const lines = [
  "function restrictionReserved(): string { return " + JSON.stringify(reserved) + "; }",
  "function restrictionCheck(hasScope: boolean, hasAllow: boolean, hasDeny: boolean, reserved: boolean, unknown: boolean): string {",
];
for (const [i, g] of guards.entries()) {
  assert.ok(ts.isThrowStatement(g.thenStatement.statements[0]));
  lines.push("if (" + lower(g.expression) + ") return " + JSON.stringify(codes[i]) + ";");
}
lines.push('return "accepted";', "}");
fs.writeFileSync(path.join(out, "RestrictionProgram.ts"), lines.join("\n") + "\n");
