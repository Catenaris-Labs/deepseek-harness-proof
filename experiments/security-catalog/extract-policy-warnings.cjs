// Lower the actual Set guard, mutation, ordered warn calls and message templates.
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
module.exports=function extract(compiler,root,out){
  const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const src=require("./source-fixture.cjs")(compiler,root).file("api/remote-access/src/index.ts");
  const template=(node,bindings)=>{
    assert.ok(ts.isTemplateExpression(node));
    return [JSON.stringify(node.head.text),...node.templateSpans.flatMap(s=>{
      const value=bindings[s.expression.getText()];
      assert.ok(value,s.expression.getText());
      return [value,JSON.stringify(s.literal.text)];
    })].join(" ++ ");
  };
  const purpose=[];
  for(const [method,key] of [["bindingsOf","listing"],["evaluate","condition"],["explain","explanation"]]){
    const caught=only(decl(src,method),ts.isCatchClause);
    const call=only(caught,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.report");
    assert.equal(call.arguments[0].getText(),"entry");
    assert.equal(call.arguments[2].getText(),caught.variableDeclaration.name.getText());
    purpose.push("def "+key+" (action : String) := "+template(call.arguments[1],{action:"action",purpose:"action","request.action":"action"}));
  }
  const report=decl(src,"report").body.statements;
  assert.equal(report.length,4);
  const [guard,mark,...warnings]=report;
  assert.ok(ts.isIfStatement(guard)&&ts.isReturnStatement(guard.thenStatement)&&!guard.elseStatement);
  assert.equal(guard.expression.getText(),"this.reported.has(entry)");
  assert.equal(mark.expression.getText(),"this.reported.add(entry)");
  const emissions=warnings.map(s=>{
    const call=s.expression;
    assert.equal(call.expression.getText(),"this.ctx.logger.warn");
    assert.equal(call.arguments.length,1);
    const arg=call.arguments[0];
    if(ts.isTemplateExpression(arg))return ".heading ("+template(arg,{"JSON.stringify(entry.kind)":"AccountWire.quoted kind",action:"purpose"})+")";
    assert.equal(arg.getText(),"error");
    return ".payload err";
  });
  const invalidate=decl(src,"invalidate").body.statements[0];
  assert.equal(invalidate.expression.getText(),"this.reported.clear()");
  const profile=require("./policy-profile.cjs")(compiler,root);
  const literal=values=>"["+values.map(s=>JSON.stringify(s)).join(",")+"]";
  fs.writeFileSync(path.join(out,"PolicyWarningData.lean"),["import Refusal","namespace HarnessSecurity.PolicyWarningData",
    "def webBundles : List String := "+literal(profile.bundles),
    "def directlyMountedPolicyKinds : List String := "+literal(profile.reachable.map(r=>r[1])),
    ...purpose,"inductive Warning (ε : Type) | heading (text : String) | payload (err : ε) deriving Repr, DecidableEq",
    "def report (seen : List Nat) (id : Nat) (kind purpose : String) (err : ε) : List Nat × List (Warning ε) :=",
    "  if id ∈ seen then (seen,[]) else (id :: seen,["+emissions.join(",")+"])",
    "def invalidate (_ : List Nat) : List Nat := []","end HarnessSecurity.PolicyWarningData",""].join("\n"));
};
