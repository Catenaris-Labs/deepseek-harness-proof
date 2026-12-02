// Lower the ordered URLSearchParams fields and fetch options of both token
// exchange functions. Refuse to omit a newly added form field or HTTP option.
const assert = require("node:assert/strict");

module.exports = function projectPiOAuth({ts, token, decl, call, fn}) {
  const expr = (name) => decl(token, name).initializer;
  function constant(node) {
    if (ts.isStringLiteral(node) || ts.isNumericLiteral(node)) return node.text;
    if (ts.isIdentifier(node)) return constant(expr(node.text));
    if (ts.isTemplateExpression(node)) {
      return node.head.text + node.templateSpans.map(span => constant(span.expression) + span.literal.text).join("");
    }
    throw Error("Unexpected token request constant: " + node.getText());
  }
  const refresh = decl(token, "refreshAccessToken");
  assert.equal(decl(refresh, "clientId").initializer.getText(), "credential.clientId");
  const guard = refresh.body.statements[1];
  assert.ok(ts.isIfStatement(guard) && ts.isThrowStatement(guard.thenStatement.statements[0]));
  assert.equal(guard.expression.getText(), 'typeof clientId !== "string" || clientId.trim().length === 0');
  for (const [handler, name, params, vars] of [
    [refresh, "piRefreshForm", "clientId: string, refresh: string", {clientId:"clientId", "credential.refresh":"refresh"}],
    [decl(token, "exchangeAuthorizationCode"), "piCodeForm", "clientId: string, code: string, verifier: string",
      {clientId:"clientId", code:"code", verifier:"verifier"}],
  ]) {
    const invocation = call(handler, "requestToken");
    const [form, signal] = invocation.arguments;
    assert.equal(signal.getText(), "signal");
    assert.ok(ts.isNewExpression(form) && form.expression.getText() === "URLSearchParams");
    const fields = form.arguments[0].properties.flatMap(p => {
      assert.ok(ts.isShorthandPropertyAssignment(p) || ts.isPropertyAssignment(p));
      const value = p.initializer ?? p.name;
      return [JSON.stringify(p.name.text), Object.hasOwn(vars,value.getText()) ? vars[value.getText()] : JSON.stringify(constant(value))];
    });
    fn(name, params, "string[]", "[" + fields.join(", ") + "]");
  }
  const [url, options] = call(decl(token, "requestToken"), "fetch").arguments;
  assert.equal(url.getText(), "TOKEN_URL");
  assert.deepEqual(options.properties.map(p=>p.name.text), ["method","headers","body","signal"]);
  assert.equal(options.properties[2].getText(), "body");
  assert.equal(options.properties[3].getText(), "signal");
  fn("piTokenMethod", "", "string", JSON.stringify(constant(options.properties[0].initializer)));
  const headers = options.properties[1].initializer.properties.flatMap(p => [p.name.text,constant(p.initializer)]);
  fn("piTokenHeaders", "", "string[]", JSON.stringify(headers));
};
