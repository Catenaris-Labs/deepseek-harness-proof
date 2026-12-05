const assert = require("node:assert/strict");

module.exports = function connectionDisplay({pi, sdk, ts, decl, only}) {
  const errors = pi("ai/src/utils/error-body.ts");
  const retry = pi("ai/src/utils/provider-retry.ts");
  const client = sdk("client.ts");
  const compact = node => node.getText().replace(/\s+/g, "");
  function requireShape(node, ...parts) {
    for (const part of parts) assert.ok(compact(node).includes(part), part);
  }
  const failure = decl(client, "getConnectionErrorMessage");
  const mismatch = decl(client, "isUndiciDispatcherVersionMismatchError");
  const match = only(mismatch, ts.isIfStatement);
  const loop = only(mismatch, ts.isForStatement);
  const hint = only(failure, ts.isNoSubstitutionTemplateLiteral).text;
  const timeout = decl(client, "isTimeout").initializer;
  assert.equal(only(timeout, ts.isRegularExpressionLiteral).text, "/timed? ?out/i");
  requireShape(timeout, "isAbortError(response)", "String(response)+('cause'inresponse?String(response.cause):'')");
  requireShape(sdk("internal/errors.ts"), "name==='AbortError'", ".includes('FetchRequestCanceledException')");
  requireShape(match, "err.code==='UND_ERR_INVALID_ARG'", "err.message.includes('invalidonRequestStartmethod')");
  requireShape(loop, "current&&typeofcurrent==='object'", "current=err.cause");
  const depth = only(loop.condition, ts.isNumericLiteral).text;
  const headerTimeout = decl(client, "timeoutError").initializer.whenTrue.arguments[0].properties[0].initializer;
  const headerText = [headerTimeout.left,headerTimeout.right].map(node => node.text).join("");
  assert.ok(headerText.startsWith("Request timed out."));
  requireShape(client, "throwObject.assign(timeoutError,{cause:response})",
    "message:getConnectionErrorMessage(response),cause:response", "transportCause.code==='UND_ERR_HEADERS_TIMEOUT'");
  const classes = sdk("core/error.ts");
  function defaultMessage(name) {
    const cls = only(classes, node => ts.isClassDeclaration(node) && node.name?.text === name);
    return only(cls, node => ts.isBinaryExpression(node) && node.left.getText() === "message").right.text;
  }
  const cancel = only(decl(retry, "createAbortError"), ts.isNewExpression).arguments[0].text;
  requireShape(decl(retry, "retryProviderRequest"), "if(options.signal?.aborted)throwcreateAbortError()");
  const cause = decl(errors, "withCauseDetail");
  requireShape(cause, "depth<MAX_CAUSE_DEPTH&&currentinstanceofError", "deepest=current;current=current.cause",
    "(deepest.message||deepest.name).trim()", "!detail.includes(String(code))",
    "!detail||error.message.includes(detail)");
  // LSC accepts these branch bodies after replacing JS string truthiness
  // and includes with explicit booleans. Keep the source's templates.
  const addCode = only(cause, node => ts.isBinaryExpression(node) && node.left.getText() === "detail");
  const join = cause.body.statements.at(-1).expression;
  const select = (expr, expected, test, replace) => {
    assert.ok(ts.isConditionalExpression(expr));
    assert.equal(expr.condition.getText(), expected);
    return test+" ? "+replace(expr.whenTrue.getText())+" : "+replace(expr.whenFalse.getText());
  };
  const codeExpr = select(addCode.right, "detail", 'detail !== ""', value => value.replace("String(code)", "code"));
  const joinExpr = select(join, "error.message", 'outer !== ""', value => value.replace("error.message", "outer"));
  const source = {
    piConnectionDefault: defaultMessage("APIConnectionError"),
    piConnectionTimeout: defaultMessage("APIConnectionTimeoutError"),
    piConnectionHeadersTimeout: headerText, piConnectionMismatch: hint, piConnectionCancelled: cancel,
  };
  for (const value of Object.values(source)) assert.equal(typeof value,"string");
  return Object.entries(source).map(([name,value]) =>
    "function "+name+"(): string { return "+JSON.stringify(value)+"; }").concat([
      "function piConnectionCode(detail: string,code: string,contains: boolean): string { return contains ? detail : ("+codeExpr+"); }",
      'function piConnectionJoin(outer: string,detail: string,contains: boolean): string { return detail === "" || contains ? outer : ('+joinExpr+'); }',
      "function piConnectionCauseDepth(): number { return "+decl(errors,"MAX_CAUSE_DEPTH").initializer.text+"; }",
      "function piConnectionScanDepth(): number { return "+depth+"; }",
    ]).join("\n")+"\n";
};
