const assert = require("node:assert/strict");
module.exports = ({ts, pi, decl}) => {
  const analyze = require("./pi-hook-capability.cjs")({ts,pi,decl});
  const catalog = pi("coding-agent/src/extensions/index.ts");
  const cli = decl(pi("coding-agent/src/main.ts"), "extensionFactories");
  assert.equal(cli.initializer.getText(), "[...builtInExtensions, ...(options?.extensionFactories ?? [])]");
  for (const path of ["codemode/tool.ts","llama/provider.ts"]) pi("coding-agent/src/extensions/"+path);
  const loader = pi("coding-agent/src/core/resource-loader.ts");
  assert.equal(decl(loader,"isBuiltinExtension").body.statements[0].expression.getText(),
    'typeof input !== "function" && input.builtin === true');
  const names = new Set();
  const imports = new Map(catalog.statements.filter(ts.isImportDeclaration)
    .map(s => [s.importClause?.name?.text, s.moduleSpecifier.text]));
  const rows = decl(catalog, "builtInExtensions").initializer.elements.map(entry => {
    const props = new Map(entry.properties.map(p => [p.name.getText(), p.initializer]));
    const name = props.get("name").text;
    assert.equal(props.get("builtin").kind, ts.SyntaxKind.TrueKeyword);
    assert.ok(ts.isStringLiteral(props.get("name")) && !names.has(name));
    names.add(name);
    const path = imports.get(props.get("factory").getText());
    assert.ok(path?.startsWith("./") && path.endsWith("/index.ts"));
    const tree = pi("coding-agent/src/extensions/" + path.slice(2));
    const events = analyze(tree, path);
    return "(" + JSON.stringify(name) + ", [" + events.join(", ") + "])";
  });
  assert.ok(rows.length > 0);
  return "namespace HarnessSecurity.PiPayloadHook\n" +
    "def directRegistrations : List (String × List String) := [\n  " +
    rows.join(",\n  ") + "]\nend HarnessSecurity.PiPayloadHook\n";
};
