const assert = require("node:assert/strict");
module.exports = function extract({ts, pi, only, decl, call, write}) {
  const text = pi("ai/src/utils/text.ts");
  const provider = pi("ai/catalog/providers/deepseek.ts");
  const config = only(provider, n => ts.isPropertyAssignment(n) && n.name.getText() === "finalize");
  const branch = only(config, ts.isIfStatement);
  assert.equal(branch.thenStatement.statements.length, 1);
  assert.equal(call(branch, "mergeCompat").arguments[1].getText().replace(/\s/g,""),
    "{supportsMidConvoSystemMessages:true}");
  const adapter = pi("ai/src/api/openai-completions.ts");
  const detected = only(decl(adapter, "detectCompat"), n => ts.isPropertyAssignment(n) &&
    n.name.getText() === "supportsMidConvoSystemMessages");
  assert.equal(detected.initializer.getText(), "false");
  const format = call(decl(text, "renderSystemMessageUpdate").body.statements[3], "parts.push").arguments[0];
  assert.ok(ts.isConditionalExpression(format));
  assert.equal(format.condition.getText(), "value === null");
  function template(t) {
    assert.ok(ts.isTemplateExpression(t));
    const pieces = [JSON.stringify(t.head.text)];
    for (const span of t.templateSpans) {
      assert.ok(["name","value"].includes(span.expression.getText()));
      pieces.push(span.expression.getText(), JSON.stringify(span.literal.text));
    }
    return pieces.join(" + ");
  }
  const join = call(decl(text, "getSystemMessageText"), "parts.filter((part) => part.length > 0).join");
  assert.equal(join.arguments[0].text, call(decl(text, "renderSystemMessageUpdate"), "parts.join").arguments[0].text);
  const sections = pi("coding-agent/src/core/system-prompt.ts");
  const diff = decl(sections, "diffSystemPromptSections");
  assert.equal(only(diff, n => ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken).getText(), "previous[name] !== text");
  write([
    'function promptMidstream(id: string): boolean { return '+branch.expression.getText().replace("model.id","id")+'; }',
    'function promptChange(name: string, value: string, removed: boolean): string { return removed ? '+
      template(format.whenTrue)+' : '+template(format.whenFalse)+'; }',
    'function promptSeparator(): string { return '+join.arguments[0].getText()+'; }',
  ].join("\n")+"\n");
};
