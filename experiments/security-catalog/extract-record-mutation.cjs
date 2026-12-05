// The validator consumes TypeScript ApiKeyRecord inputs. Normalize only the
// optional-key and string-length tests. Keep short-circuit order from the AST.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,write}) {
  const source = dsh("credentials/credentials-local/src/index.ts");
  const validator = decl(source,"assertStorableApiKey").body.statements;
  const [key,entries] = validator;
  assert.equal(validator.length,2);
  assert.equal(entries.expression.getText(),"Object.entries(record.env ?? {})");
  const [checkName,checkValue] = entries.statement.statements;
  assert.equal(checkName.getText(),"credentialRef(name)");
  assert.equal(entries.statement.statements.length,2);
  assert.equal(key.expression.left.getText(),"record.key !== undefined");
  assert.equal(key.expression.right.getText(),"record.key.length === 0");
  assert.equal(checkValue.expression.getText(),"value.length === 0");
  const lowered = key.expression.getText().replace("record.key !== undefined","present")
    .replace("record.key.length === 0","empty");
  const lines = ["function rwBadKey(present: boolean, empty: boolean): boolean { return "+lowered+"; }"];
  for(const [name,guard] of [["Key",key],["Env",checkValue]]) {
    const error = only(guard.thenStatement,ts.isThrowStatement).expression;
    const template = error.arguments[0];
    const args = template.templateSpans.map(s=>s.expression.getText());
    assert.deepEqual(args,name==="Key"?["key"]:["key","name"]);
    const body = [JSON.stringify(template.head.text)];
    for(const span of template.templateSpans) body.push(span.expression.getText(),JSON.stringify(span.literal.text));
    lines.push("function rw"+name+"Class(): string { return "+JSON.stringify(error.expression.getText())+"; }",
      "function rw"+name+"Message("+args.map(a=>a+": string").join(",")+"): string { return "+body.join(" + ")+"; }");
  }
  const modify = decl(source,"modifyRecord");
  const call = (where,name) => only(where,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
  const steps = call(modify,"withFileLock").arguments[1].body.statements;
  assert.deepEqual(steps.slice(0,4).map(s=>s.getText()),[
    "await this.reconcileFromDisk()", "const current = this.records.get(key)", "const next = await mutate(current)",
    "if (next === undefined) return current"]);
  assert.equal(steps[4].expression.getText(),"next.kind === 'grant'");
  assert.deepEqual(call(steps[4].elseStatement,"assertStorableApiKey").arguments.map(a=>a.getText()),["key","next"]);
  assert.equal(call(steps[4].thenStatement,"assertJsonValue").arguments[1].getText(),"next.payload");
  assert.deepEqual(steps.slice(5).map(s=>s.getText()),[
    "const nextText = renderRecord(this.text, key, next)",
    "await writeFileAtomic(this.spec.filename, nextText, { mode: 0o600, dirMode: 0o700 })",
    "this.text = nextText", "this.records.set(key, next)", "this.notifyRecordUpdated(key)", "return next"]);
  write(lines.join("\n")+"\n");
};
