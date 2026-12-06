// Project the two Promise resolvers and every serviceAsk switch arm. Local
// Promise first-settlement semantics are supplied separately by ApprovalRace.
const assert=require("node:assert/strict");
module.exports=({ts,dsh,decl,only,call,field,lower})=>{
  const service=dsh("interaction/user-approval/src/index.ts");
  const pipeline=dsh("core/tools/src/pipeline.ts");
  const codes=dsh("core/tools/src/error-codes.ts");
  const decide=decl(service,"decide"),steps=decide.body.statements;
  const text=n=>n.getText();
  assert.equal(steps.length,6);
  assert.equal(steps[0].getText(),"const signal = req.signal");
  const [early,never]=steps.slice(1,3);
  const chain=decl(decide,"answer").initializer;
  assert.equal(chain.expression.name.text,"then");
  const dispatch=chain.expression.expression;
  assert.equal(dispatch.expression.getText(),"Promise.resolve().then");
  const waterfall=call(dispatch.arguments[0],"this.ctx.waterfall");
  assert.equal(waterfall.arguments[1].text,"approval/request");
  assert.equal(waterfall.arguments[2].getText(),"req");
  assert.equal(waterfall.arguments[3].body.arguments[0].text,"unavailable");
  assert.equal(chain.arguments[0].body.getText(),"OUTCOMES.includes(outcome) ? outcome : 'unavailable'");
  assert.equal(steps[4].expression.getText(),"signal === undefined");
  assert.equal(steps[4].thenStatement.getText(),"return answer");
  const promise=steps[5].expression.expression;
  assert.ok(ts.isNewExpression(promise)&&promise.expression.getText()==="Promise");
  const cb=promise.arguments[0].body.statements;
  const abort=decl(cb[0],"onAbort").initializer;
  const add=call(cb[1],"signal.addEventListener");
  assert.deepEqual(add.arguments.map(text),["'abort'","onAbort","{ once: true }"]);
  const delivered=call(cb[2],"answer.then").arguments[0];
  for(const f of [abort,delivered]){
    assert.deepEqual(f.body.statements.map(stmt=>stmt.expression.expression.getText()),
      ["signal.removeEventListener","resolve"]);
    assert.deepEqual(call(f,"signal.removeEventListener").arguments.map(text),["'abort'","onAbort"]);
  }
  assert.equal(call(delivered,"resolve").arguments[0].getText(),delivered.parameters[0].getText());
  const lit=node=>{assert.ok(ts.isStringLiteral(node));return JSON.stringify(node.text);};
  const ask=decl(pipeline,"serviceAsk"),branches=ask.body.statements.filter(ts.isIfStatement);
  assert.deepEqual(branches.map(b=>text(b.expression)),["approval === undefined","exec.agent === undefined"]);
  const sw=only(ask,ts.isSwitchStatement);
  assert.equal(sw.expression.getText(),"outcome");
  assert.equal(decl(ask,"outcome").initializer.getText().startsWith("await approval.request("),true);
  assert.ok(branches[1].end<=decl(ask,"outcome").pos&&decl(ask,"outcome").end<=sw.pos);
  const unreachable=decl(dsh("util/values/src/index.ts"),"assertNever").body.statements;
  assert.equal(unreachable.length,2);
  assert.ok(ts.isVariableStatement(unreachable[0])&&ts.isThrowStatement(unreachable[1]));
  const helper=decl(pipeline,"approvalDenial").body.statements[0].expression;
  assert.equal(field(helper,"kind").text,"deny");
  assert.equal(field(helper,"info").properties[1].getText(),"code");
  const arm=b=>{
    const obj=only(b,ts.isReturnStatement).expression,decision=field(obj,"decision");
    const flag=field(obj,"approvalCancelled").getText();
    assert.ok(["true","false"].includes(flag));
    if(ts.isObjectLiteralExpression(decision))return [lit(field(decision,"kind")),flag,'""'];
    assert.equal(decision.expression.getText(),"approvalDenial");
    return [lit(field(helper,"kind")),flag,lit(decl(codes,text(decision.arguments[1])).initializer)];
  };
  const values=sw.caseBlock.clauses.filter(ts.isCaseClause).map(c=>[lit(c.expression),arm(c)]);
  const fallback=sw.caseBlock.clauses.at(-1);
  assert.ok(ts.isDefaultClause(fallback));
  assert.equal(fallback.statements[0].getText(),"return assertNever(outcome, 'ApprovalOutcome')");
  const [absent,noAgent]=branches.map(arm);
  const prepare=decl(pipeline,"prepare");
  const cancelled=only(prepare,n=>ts.isIfStatement(n)&&n.expression.getText().includes("&& askResolution.approvalCancelled"));
  const denial=only(prepare,n=>ts.isIfStatement(n)&&n.expression.getText()==="denial !== undefined");
  assert.ok(cancelled.end<=denial.pos);
  const abortResult=field(only(cancelled.thenStatement,ts.isReturnStatement).expression,"result").expression.getText();
  const abortInfo=field(field(only(decl(pipeline,abortResult),ts.isReturnStatement).expression,"error"),"info");
  const abortCode=decl(dsh("core/tools/src/contracts.ts"),field(abortInfo,"code").getText()).initializer;
  assert.equal(denial.thenStatement.statements[0].getText(),"const { reason: denialReason, info: denialInfo } = denial");
  const info=field(call(denial,"this.materializeFinalResult").arguments[0],"error").properties[1];
  assert.equal(info.getText(),"...denialInfo === undefined ? {} : { info: denialInfo }");
  const output=[
    "function raceInitial(signal: boolean, aborted: boolean, policy: string): string {",
    "  if (signal && "+lower(early.expression,{"signal?.aborted":"aborted"})+") return "+lit(early.thenStatement.expression)+";",
    "  if ("+lower(never.expression,{"this.effectivePolicy(session)":"policy"})+") return "+lit(never.thenStatement.expression)+";",
    "  return '';","}",
    "function arDeniedCode(caller: boolean, cancelled: boolean, code: string): string { return "+
      lower(cancelled.expression,{"this.callerCancelled(exec)":"caller","askResolution.approvalCancelled":"cancelled"})+
      " ? "+lit(abortCode)+" : code; }",
    "function raceAbort(): string { return "+lit(call(abort,"resolve").arguments[0])+"; }",
    "function raceFailure(): string { return "+lit(chain.arguments[1].body)+"; }",
  ];
  for(const [i,fn,type,unknown] of [[0,"Kind","string","'throw'"],[1,"Cancelled","boolean","false"],[2,"Code","string","''"]]){
    output.push("function ar"+fn+"(service: boolean, agent: boolean, outcome: string): "+type+" {",
      "  if (!service) return "+absent[i]+";","  if (!agent) return "+noAgent[i]+";");
    for(const [label,result] of values)output.push("  if (outcome === "+label+") return "+result[i]+";");
    output.push("  return "+unknown+";","}");
  }
  return output.join("\n")+"\n";
};
