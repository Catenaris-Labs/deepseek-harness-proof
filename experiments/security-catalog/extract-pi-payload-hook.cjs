// The two definedness checks are generated; asynchronous dispatch is translated
// in PiPayloadHook.lean and compared with the actual methods in the native fixture.
const assert = require("node:assert/strict");
module.exports = ({ts, pi, decl, only}) => {
  const runner = pi("coding-agent/src/core/extensions/runner.ts");
  const sdk = pi("coding-agent/src/core/sdk.ts");
  const provider = pi("ai/src/api/openai-responses.ts");
  function defined(fn, guard, variable) {
    assert.ok(ts.isBinaryExpression(guard));
    assert.equal(guard.left.getText(), variable);
    assert.equal(guard.right.getText(), "undefined");
    const op = new Map([[ts.SyntaxKind.ExclamationEqualsEqualsToken, "!"],
      [ts.SyntaxKind.EqualsEqualsEqualsToken, ""]]).get(guard.operatorToken.kind);
    assert.notEqual(op, undefined);
    return "function " + fn + "(isUndefined: boolean): boolean { return " + op + "isUndefined; }";
  }
  const emit = decl(runner, "emitBeforeProviderRequest");
  const inner = only(emit, n => ts.isIfStatement(n));
  const next = decl(provider, "nextParams");
  const statements = next.parent.parent.parent.statements;
  const i = statements.indexOf(next.parent.parent);
  const providerGuard = statements[i + 1];
  assert.equal(next.initializer.getText(), "await options?.onPayload?.(params, model)");
  assert.equal(providerGuard.thenStatement.statements[0].expression.left.getText(), "params");
  assert.equal(providerGuard.thenStatement.statements[0].expression.right.expression.getText(), "nextParams");
  const create = only(statements[i + 3], n => ts.isCallExpression(n) && n.expression.getText() === "client.responses.create");
  assert.equal(create.arguments[0].getText(), "params");
  assert.equal(decl(sdk, "transformProviderPayload").initializer.body.statements[1].expression.getText(),
    '!runner?.hasHandlers("before_provider_request")');
  assert.equal(inner.thenStatement.statements[0].expression.getText(), "currentPayload = handlerResult");
  return [defined("hookDefined", inner.expression, "handlerResult"),
    defined("providerDefined", providerGuard.expression, "nextParams")].join("\n") + "\n";
};
