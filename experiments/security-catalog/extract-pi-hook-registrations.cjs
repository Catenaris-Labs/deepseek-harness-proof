// Inventory of literal pi.on calls in the entry modules selected by the stock
// CLI. This projection deliberately makes no assumptions about indirect calls.
const assert = require("node:assert/strict");
module.exports = ({ts, pi, decl}) => {
  const catalog = pi("coding-agent/src/extensions/index.ts");
  const cli = decl(pi("coding-agent/src/main.ts"), "extensionFactories");
  assert.equal(cli.initializer.getText(), "[...builtInExtensions, ...(options?.extensionFactories ?? [])]");
  const imports = new Map(catalog.statements.filter(ts.isImportDeclaration)
    .map(s => [s.importClause?.name?.text, s.moduleSpecifier.text]));
  const rows = decl(catalog, "builtInExtensions").initializer.elements.map(entry => {
    const props = new Map(entry.properties.map(p => [p.name.getText(), p.initializer]));
    const name = props.get("name").text;
    const path = imports.get(props.get("factory").getText());
    assert.ok(path?.startsWith("./") && path.endsWith("/index.ts"));
    const tree = pi("coding-agent/src/extensions/" + path.slice(2));
    const events = [];
    function visit(n) {
      if (ts.isPropertyAccessExpression(n) && n.getText() === "pi.on") {
        assert.ok(ts.isCallExpression(n.parent) && n.parent.expression === n);
        const event = n.parent.arguments[0];
        assert.ok(ts.isStringLiteral(event));
        events.push(event.getText());
      }
      ts.forEachChild(n, visit);
    }
    visit(tree);
    return "(" + JSON.stringify(name) + ", [" + events.join(", ") + "])";
  });
  assert.ok(rows.length > 0);
  return "namespace HarnessSecurity.PiPayloadHook\n" +
    "def directRegistrations : List (String × List String) := [\n  " +
    rows.join(",\n  ") + "]\nend HarnessSecurity.PiPayloadHook\n";
};
