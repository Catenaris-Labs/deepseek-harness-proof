// Read the selector in statement order. WeakMap and Symbol use JS identity,
// represented by opaque object/token labels in ResultOwner.lean.
module.exports = ({ts, gate, decl, only, lower}) => {
  const assert = require("node:assert/strict");
  const method = name => only(gate, n => ts.isMethodDeclaration(n) && n.name.getText() === name);
  const call = (scope, name) => only(scope,n => ts.isCallExpression(n) && n.expression.getText() === name);
  const mint = decl(gate,"createExecutionToken");
  assert.equal(mint.body.statements.length,1);
  assert.ok(ts.isAsExpression(mint.body.statements[0].expression));
  assert.equal(mint.body.statements[0].expression.expression.getText(), "Symbol('dsh.tool.execution')");
  assert.equal(call(method("createExecution"),"createExecutionToken").parent.name.text,"token");
  const mark = method("markCanonical").body.statements;
  assert.deepEqual(mark.map(s=>s.expression.getText()),["this.canonicalResults.set(result, exec.token)","result"]);
  const [reuse, error, lookup, missing, success, result] = method("normalizeDispatchResult").body.statements;
  assert.equal(reuse.thenStatement.expression.getText(), "result");
  function fields(obj) { return obj.properties.map(p => p.getText().replace(/\s+/gu," ")); }
  const wrap = node => {
    assert.equal(node.expression.getText(),"this.markCanonical");
    assert.equal(node.arguments[0].getText(),"exec");
    return fields(node.arguments[1]);
  };
  const contexts = "...result.additionalContexts !== undefined ? { additionalContexts: result.additionalContexts } : {}";
  assert.deepEqual(wrap(error.thenStatement.statements[0].expression),["isError: true","error: result.error",
    "content: result.content","...result.meta !== undefined ? { meta: result.meta } : {}",contexts]);
  assert.equal(lookup.declarationList.declarations[0].initializer.getText(),
    "this.resolveExecution(exec.name, exec.agent, exec.parent !== undefined, exec.toolSet)");
  assert.equal(missing.thenStatement.expression.getText(),"new ToolNotFoundError(exec.name)");
  assert.equal(success.declarationList.declarations[0].initializer.getText(),"this.createSuccessResult(exec, tool, result.value)");
  assert.deepEqual(wrap(result.expression),["...normalized",contexts]);
  const make = method("createSuccessResult");
  const inner = call(make,"this.markCanonical");
  assert.equal(inner.parent.kind,ts.SyntaxKind.ReturnStatement);
  const build = ["snapshotToolValue","validateJsonSchemaValue","tool.output.render","tool.output.presentationMeta",
    "this.concludingExecutions.has","this.materializeFinalResult"].map(name=>call(make,name));
  assert.ok(build.slice(1).every((node,i)=>node.pos>build[i].pos));
  assert.ok(inner.arguments[1].getText().includes("this.materializeFinalResult("));
  const deferred = method("dispatch").body.statements[0].tryBlock;
  const merge = call(deferred,"this.markCanonical").arguments[1];
  assert.deepEqual(fields(merge),["...normalized","additionalContexts: [ ...deferredContexts, ...normalized.additionalContexts ?? [], ]"]);
  return "function roRoute(owned: boolean, failed: boolean): string { if ("+
    lower(reuse.expression,{"this.canonicalResults.get(result) === exec.token":"owned"})+
    ') return "reuse"; if ('+lower(error.expression,{"result.isError":"failed"})+
    ') return "error"; return "validate"; }\n';
};
