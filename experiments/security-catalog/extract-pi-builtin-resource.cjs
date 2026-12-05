// Default builtin resource fields before path deduplication. Translate the
// template parts, metadata and the empty-override default with LemmaScript.
const assert = require("node:assert/strict");
module.exports = ({ts,pi,decl,only}) => {
  const source = pi("coding-agent/src/core/package-manager.ts");
  const loop = only(source,n => ts.isForOfStatement(n) && n.expression.getText() === "this.builtinExtensions");
  const template = decl(loop,"path").initializer;
  assert.ok(ts.isTemplateExpression(template));
  const variables = {BUILTIN_PATH_PREFIX:"scheme",name:"name"};
  const parts = [JSON.stringify(template.head.text)];
  for (const span of template.templateSpans) {
    const arg = variables[span.expression.getText()];
    assert.ok(arg);
    parts.push(arg,JSON.stringify(span.literal.text));
  }
  const insert = only(loop,n => ts.isCallExpression(n) && n.expression.getText() === "this.addResource");
  const [map,path,meta,enabled] = insert.arguments;
  assert.equal(map.getText(),"accumulator.extensions");
  assert.equal(path.getText(),"path");
  assert.equal(enabled.getText(),"projectEnabled ?? isEnabledByOverrides(path, globalSettings.extensions ?? [], globalBaseDir)");
  const fields=new Map(meta.properties.map(p=>[p.name.text,p.initializer]));
  const scope=fields.get("scope");
  assert.equal(scope.condition.getText(),"projectEnabled === undefined");
  const fallback=decl(decl(source,"isEnabledByOverrides"),"enabled").initializer;
  assert.equal(fallback.kind,ts.SyntaxKind.TrueKeyword);
  return [
    "function builtinResourcePath(scheme: string,name: string): string { return "+parts.join(" + ")+"; }",
    "function builtinResourceSource(): string { return "+fields.get("source").getText()+"; }",
    "function builtinResourceScope(absent: boolean): string { return absent ? "+scope.whenTrue.getText()+" : "+scope.whenFalse.getText()+"; }",
    "function builtinResourceOrigin(): string { return "+fields.get("origin").getText()+"; }",
    "function builtinResourceDefault(): boolean { return "+fallback.getText()+"; }"
  ].join("\n")+"\n";
};
