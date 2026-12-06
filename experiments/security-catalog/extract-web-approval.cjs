// Lower the registered scoped listener and its Promise bridge. Fail if the
// registration, captured identity, forwarding arguments or fallback changes.
module.exports = function extract({ts, dsh, decl, only, call, field, lower}) {
  const assert = require("node:assert/strict");
  const api = dsh("api/remotes/src/index.ts");
  const events = dsh("api/remotes/src/remote-events.ts");
  const approval = only(events, node => ts.isObjectLiteralExpression(node) &&
    node.properties.some(p => p.initializer?.text === "approval/request"));
  assert.equal(field(approval, "mode").text, "waterfall");
  const source = decl(api, "remoteEventSource");
  const listener = only(source, ts.isFunctionExpression);
  const register = only(source, node => ts.isCallExpression(node) && node.expression.getText() === "ctx.on" &&
    node.arguments.some(arg => arg.pos <= listener.pos && listener.end <= arg.end));
  assert.equal(register.arguments[0].getText(), "event as never");
  const mode = only(source, node => ts.isIfStatement(node) && node.expression.getText() === "mode === 'emit'");
  assert.ok(mode.end <= register.pos);
  const [carrier, absent, agent, mismatch, forward] = listener.body.statements;
  assert.equal(carrier.declarationList.declarations[0].initializer.getText(), "carrierKeyOf(this)");
  assert.equal(absent.thenStatement.getText(), "return next()");
  assert.equal(agent.declarationList.declarations[0].initializer.getText(), "(request as { readonly agent?: Agent }).agent");
  assert.ok(ts.isThrowStatement(mismatch.thenStatement.statements[0]));
  assert.equal(forward.expression.expression.getText(), "forwardWaterfall");
  assert.deepEqual(forward.expression.arguments.map(n => n.getText()),
    ["queue", "event", "request", "{ value: agent.ctx, subject: agent, agentId: agent.id }", "next"]);

  const bridge = decl(api, "forwardWaterfall");
  const dispatch = decl(bridge, "dispatch").initializer;
  const resolve = field(dispatch, "resolve");
  const [branch, delegated] = resolve.body.statements;
  const [value, done] = branch.thenStatement.statements;
  assert.equal(value.expression.getText(), "settled.resolve(outcome.value)");
  assert.ok(ts.isReturnStatement(done) && !done.expression);
  const next = "void Promise.resolve().then(next).then(settled.resolve, settled.reject)";
  assert.equal(delegated.getText(), next);
  assert.equal(field(dispatch, "reject").getText(), "settled.reject");
  const refused = only(bridge, n => ts.isIfStatement(n) && n !== branch);
  assert.equal(refused.thenStatement.getText(), next);
  assert.equal(call(refused, "queue.push").arguments[0].getText(), "dispatch");
  assert.equal(bridge.body.statements.at(-1).getText(), "return settled.promise");
  assert.equal(decl(bridge, "settled").initializer.getText(), "Promise.withResolvers<unknown>()");
  const decide = decl(dsh("interaction/user-approval/src/index.ts"), "decide");
  const terminal = call(decide, "this.ctx.waterfall").arguments[3].body;
  assert.equal(terminal.expression.getText(), "Promise.resolve");
  assert.equal(terminal.arguments.length, 1);
  assert.ok(ts.isStringLiteral(terminal.arguments[0]));
  return [
    "function webDefaultAnswer(): string { return " + JSON.stringify(terminal.arguments[0].text) + "; }",
    "function webForwardRoute(carrier: boolean, agent: boolean, same: boolean, pushed: boolean): string {",
    "  if (" + lower(absent.expression, {"carrierAgent === undefined": "!carrier"}) + ") return 'next';",
    "  if (" + lower(mismatch.expression, {"agent === undefined": "!agent", "agent !== carrierAgent": "!same"}) + ") return 'failed';",
    "  if (" + lower(refused.expression, {"queue.push(dispatch)": "pushed"}) + ") return 'next';",
    "  return 'gateway';",
    "}",
    "function webUsesValue(kind: string): boolean { return " +
      lower(branch.expression, {"outcome.kind": "kind"}) + "; }",
  ].join("\n") + "\n";
};
