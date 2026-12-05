// Project decisions for the native and outer catches; object reads that can
// fail or depend on JS identity enter as observed values at that source point.
module.exports = ({ts, gate, contract, decl, only, lower}) => {
  const assert = require("node:assert/strict");
  const method = name => only(gate, n => ts.isMethodDeclaration(n) && n.name.getText() === name);
  const caught = name => only(method(name), ts.isCatchClause).block;
  const classify = decl(gate, "isUnclassifiedCancellation");
  const guard = only(classify, ts.isIfStatement);
  const attempt = only(classify, ts.isTryStatement);
  assert.equal(guard.thenStatement.expression.getText(), "false");
  assert.equal(attempt.catchClause.block.statements[0].expression.getText(), "false");
  const test = lower(attempt.tryBlock.statements[0].expression, {
    "error === signal.reason":"same", "error instanceof Error":"instance", "error.name === 'AbortError'":"named"
  });
  const native = caught("dispatchToolBody").statements[0].expression;
  const outer = method("wrapperFailureResult").body.statements;
  const returned = outer.at(-1).expression;
  assert.equal(outer.at(-2).thenStatement.expression.getText(), "toolErrorResult(error)");
  assert.equal(native.whenFalse.getText(), "toolErrorResult(error)");
  const override = call => {
    assert.equal(call.expression.getText(), "toolErrorResult");
    const obj = call.arguments[1];
    assert.deepEqual(obj.properties.map(p => p.name.text), ["name","code"]);
    assert.equal(obj.properties[0].initializer.text, "AbortError");
    return obj.properties[1].initializer;
  };
  const choice = override(returned);
  assert.equal(choice.condition.getText(), "state.bodyInvoked");
  assert.equal(override(native.whenTrue).getText(), choice.whenTrue.getText());
  const code = node => JSON.stringify(decl(contract,node.getText()).initializer.text);
  const innerGuard = lower(native.condition, {"isAborted(signal)":"aborted","isUnclassifiedCancellation(error, signal)":"recognized"});
  const outerGuard = lower(outer.at(-2).expression, {"isAborted(state.callerSignal)":"aborted","isUnclassifiedCancellation(error, state.callerSignal)":"recognized"});
  const settlement = method("dispatch").body.statements[0].tryBlock.statements.at(-1).expression.properties[1].initializer;
  const replace = lower(settlement.condition, {"this.callerCancelled(exec)":"caller","resultWithDeferredContexts.isError":"failed"});
  assert.equal(settlement.whenTrue.expression.getText(), "this.cancellationResult");
  assert.equal(guard.expression.getText(), "errorInfo(error) !== undefined");
  return [
    "function drRecognized(classified: boolean, same: boolean, instance: boolean, named: boolean): boolean { if (classified) return false; return "+test+"; }",
    "function drNative(aborted: boolean, recognized: boolean): boolean { return "+innerGuard+"; }",
    "function drKeepOuter(aborted: boolean, recognized: boolean): boolean { return "+outerGuard+"; }",
    "function drCode(started: boolean): string { return started ? "+code(choice.whenTrue)+" : "+code(choice.whenFalse)+"; }",
    "function drReplace(caller: boolean, failed: boolean): boolean { return "+replace+"; }",""
  ].join("\n");
};
