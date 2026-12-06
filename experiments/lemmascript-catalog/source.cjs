// The printer strips comments and normalizes formatting before a projected
// method is fingerprinted. A new source shape requires reviewing the projection.
const path = require("node:path");
const { createRequire } = require("node:module");
const { createHash } = require("node:crypto");
module.exports = function source(compiler) {
  const ts = createRequire(path.resolve(compiler, "package.json"))("typescript");
  const printer = ts.createPrinter({removeComments: true});
  function parse(text) { return ts.createSourceFile("source.ts", text, ts.ScriptTarget.Latest, true); }
  function only(node, predicate) {
    const found = [];
    function visit(n) {
      if (predicate(n)) found.push(n);
      ts.forEachChild(n, visit);
    }
    visit(node);
    if (found.length !== 1) throw Error("Expected exactly one matching node, found " + found.length);
    return found[0];
  }
  function decl(tree, name) {
    return only(tree, n => (ts.isMethodDeclaration(n) || ts.isFunctionDeclaration(n) ||
      ts.isVariableDeclaration(n)) && n.name?.getText() === name);
  }
  function fingerprint(node) {
    const normalized = printer.printNode(ts.EmitHint.Unspecified, node, node.getSourceFile());
    return createHash("sha256").update(normalized).digest("hex");
  }
  function pinned(node, expected) {
    if (fingerprint(node) !== expected) throw Error("Review changed source: " + node.name.getText());
    return node;
  }
  // Type vocabulary for the catalog's projected, fully annotated function signatures.
  function projectedType(node) {
    if (node && ts.isArrayTypeNode(node)) return projectedType(node.elementType) + "[]";
    switch (node?.kind) {
      case ts.SyntaxKind.BooleanKeyword: return "boolean";
      case ts.SyntaxKind.StringKeyword: return "string";
      case ts.SyntaxKind.NumberKeyword: return "number";
      default: throw Error("Unsupported projected type: " + node?.getText());
    }
  }
  function leanType(type) {
    if (type.endsWith("[]")) return "(Array " + leanType(type.slice(0,-2)) + ")";
    return {boolean:"Bool", string:"String", number:"Int"}[type];
  }
  return {ts, parse, only, decl, fingerprint, pinned, projectedType, leanType};
};
