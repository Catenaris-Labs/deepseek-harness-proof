// Read the pinned gateway denial constructor and policy's literal reasons.
// Keep the HTTP error-envelope projection shared with the account RPC proofs.
const assert = require("node:assert/strict");
const fs = require("node:fs"), path = require("node:path");
module.exports = function extract(compiler, root, out) {
  const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler,root);
  const policy = file("api/remote-access/src/index.ts"), gateway = file("api/gateway/src/index.ts");
  const method = decl(gateway,"prepareInvocation");
  const denial = only(method,n=>ts.isNewExpression(n) && n.expression.getText()==="RemoteError" &&
    n.arguments?.[0]?.text==="remote-access/denied");
  assert.equal(denial.parent.parent.parent.expression.getText(),"decision.kind === 'deny'");
  const [code, message, details] = denial.arguments;
  const name = n=>({endpoint:"action","decision.reason":"reason"})[n.getText()];
  assert.ok(ts.isTemplateExpression(message));
  const template = [JSON.stringify(message.head.text)];
  for (const span of message.templateSpans) {
    assert.ok(name(span.expression));
    template.push(name(span.expression),JSON.stringify(span.literal.text));
  }
  const fields = details.properties.map(p=>{
    assert.ok(ts.isPropertyAssignment(p) && name(p.initializer));
    return "("+JSON.stringify(p.name.getText())+",str "+name(p.initializer)+")";
  });
  const reasonOf = obj => {
    const prop = obj.properties.find(p=>p.name.getText()==="reason");
    assert.ok(ts.isStringLiteral(prop.initializer));
    return JSON.stringify(prop.initializer.text);
  };
  const invalid = only(method,n=>ts.isConditionalExpression(n) && n.condition.getText()==="resources === undefined");
  const constants = [["invalid",reasonOf(invalid.whenTrue)],...["NO_ALLOW","POLICY_FAILED"].map((n,i)=>
    [[ "noAllow","policyFailed" ][i], reasonOf(decl(policy,n).initializer.arguments[0])])];
  const remember = only(decl(policy,"evaluate"),n=>ts.isBinaryExpression(n) &&
    n.operatorToken.kind===ts.SyntaxKind.QuestionQuestionEqualsToken);
  assert.equal(remember.getText(),"refusal ??= decision");
  // The reported exception goes to the Host logger. Verify exactly what each
  // catch returns to the decision code, without using the exception as a reason.
  for (const [name, value] of [["bindingsOf","undefined"],["evaluate","FAILED"],["explain","POLICY_FAILED"]]) {
    const caught = only(decl(policy,name),ts.isCatchClause);
    const [log, result] = caught.block.statements;
    assert.equal(caught.block.statements.length,2);
    assert.equal(log.expression.expression.getText(),"this.report");
    assert.equal(result.expression.getText(),value);
  }
  fs.writeFileSync(path.join(out,"RefusalData.lean"),[
    "import AccountUnary","namespace HarnessSecurity.RefusalData","open AccountWire",
    ...constants.map(([n,v])=>"def "+n+" := "+v),"def code := "+JSON.stringify(code.text),
    "def message (action reason : String) := "+template.join(" ++ "),
    "def details (action reason : String) := object ["+fields.join(",")+"]",
    "end HarnessSecurity.RefusalData",""].join("\n"));
};
