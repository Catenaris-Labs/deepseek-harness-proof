const assert=require("node:assert/strict");
module.exports=function({ts,dsh,decl,only,call,lower,write}) {
  const tree=dsh("core/tools/src/batch.ts"),batch=decl(tree,"executeToolBatch"),group=decl(tree,"runGroup");
  const fill=decl(group,"fillPool").initializer.body,start=decl(group,"startCall").initializer.body;
  const code=[];
  const fn=(n,args,t,v)=>code.push("function "+n+"("+args+"): "+t+" { return "+v+"; }");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const invalid=only(batch,n=>ts.isIfStatement(n)&&n.expression.getText().includes("Number.isInteger"));
  assert.ok(ts.isThrowStatement(invalid.thenStatement.statements[0]));
  assert.equal(invalid.thenStatement.statements[0].expression.expression.getText(),"RangeError");
  fn("baInvalidLimit","supplied: boolean, integerValue: boolean, belowOne: boolean","boolean",
    lower(invalid.expression,{"maxParallelToolCalls !== undefined":"supplied","Number.isInteger(maxParallelToolCalls)":"integerValue",
      "maxParallelToolCalls < 1":"belowOne"}));
  fn("baLimitMessage","","string",invalid.thenStatement.statements[0].expression.arguments[0].getText());
  assert.ok(invalid.end<decl(batch,"settlement").pos);
  const map=decl(batch,"planned").initializer;
  assert.equal(map.expression.getText(),"toolCalls.map");
  const item=map.arguments[0].body.expression;
  assert.equal(compact(item.properties[0]),"block");
  const props=item.properties[1].initializer.properties.map(compact);
  assert.deepEqual(props,["callId:block.id","name:block.name","arguments:parseArguments(block.arguments)",
    "...agent===undefined?{}:{agent}","...toolSet===undefined?{}:{toolSet}","signal"]);
  const parse=decl(tree,"parseArguments");
  const trying=only(parse,ts.isTryStatement),choiceArgs=trying.tryBlock.statements[0].expression;
  assert.equal(choiceArgs.condition.getText(),"raw");
  assert.equal(compact(choiceArgs.whenTrue),"JSON.parse(raw)");
  assert.equal(compact(choiceArgs.whenFalse),"{}");
  assert.equal(compact(trying.catchClause.block.statements[0]),"returnraw");
  fn("baHasRaw","raw: string","boolean",choiceArgs.condition.getText()+" !== ''");
  const outer=only(batch,ts.isWhileStatement),loop=only(fill,ts.isWhileStatement);
  fn("baMore","offset: number, total: number","boolean",lower(outer.expression,{"next":"offset","planned.length":"total"}));
  const choice=decl(outer,"group").initializer;
  assert.equal(compact(choice.whenTrue),"planned.slice(next)");assert.equal(compact(choice.whenFalse),"[first]");
  fn("baParallel","mode: string","boolean",choice.condition.getText());
  fn("baMayStart","aborted: boolean, index: number, width: number, flights: number, limit: number","boolean",
    lower(loop.expression,{"nextToStart":"index","group.length":"width","inFlight.size":"flights","maxParallelToolCalls":"limit"}));
  const barrier=only(fill,n=>ts.isIfStatement(n)&&n.expression.getText().includes("pipeline.executionMode"));
  assert.ok(ts.isBreakStatement(barrier.thenStatement));
  fn("baReclassify","index: number, mode: string","boolean",lower(barrier.expression.left,{"nextToStart":"index"}));
  fn("baBarrier","laterMode: string","boolean",lower(barrier.expression.right,{"pipeline.executionMode(nextCall.exec).kind":"laterMode"}));
  const work=loop.statement.statements.map(compact);
  assert.deepEqual(work.slice(2),["awaitstartCall(nextToStart)","nextToStart++","throwSchedulerFailure()",
    "awaitcommitReady()","throwSchedulerFailure()","if(signal.aborted)aborted=true"]);
  const initial=start.statements.slice(0,5).map(compact);
  assert.deepEqual(initial,["constcall=group[index]!","callSeqs[index]=settlement.start(call.block)","started++",
    "constprepared=awaitpipeline.prepare(call.exec)","throwSchedulerFailure()"]);
  const cases=only(start,ts.isSwitchStatement).caseBlock.clauses;
  assert.deepEqual(cases.filter(ts.isCaseClause).map(c=>c.expression.text),["dispatch","post-result","final-result"]);
  assert.equal(cases[1].statements.length,0);
  assert.deepEqual(cases[2].statements.map(compact),["slots[index]=prepared","break"]);
  assert.ok(ts.isDefaultClause(cases[3]));
  assert.equal(call(cases[3],"assertNever").arguments[0].getText(),"prepared");
  fn("baImmediate","kind: string","boolean",cases.slice(1,3).map(c=>"kind === "+c.expression.getText()).join(" || "));
  for(const counter of ["started","nextToStart"]) {
    assert.equal(decl(group,counter).initializer.getText(),"0");
    const inc=only(group,n=>ts.isPostfixUnaryExpression(n)&&n.operand.getText()===counter);
    assert.equal(inc.operator,ts.SyntaxKind.PlusPlusToken);
  }
  assert.equal(compact(only(outer,n=>ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.PlusEqualsToken&&n.left.getText()==="next")),"next+=outcome.consumed");
  const mismatch=group.body.statements.at(-2);
  assert.ok(ts.isIfStatement(mismatch) && ts.isThrowStatement(mismatch.thenStatement));
  assert.equal(compact(mismatch.expression),"committed!==started");
  const returns=group.body.statements.at(-1);
  assert.equal(compact(returns),"return{consumed:started,aborted:false,concluded}");
  const aborted=only(group,n=>ts.isIfStatement(n)&&n.expression.getText()==="aborted");
  assert.equal(compact(aborted.thenStatement.statements.at(-1)),"return{consumed:group.length,aborted:true,concluded}");
  assert.equal(call(aborted,"group.slice").arguments[0].getText(),"started");
  assert.equal(call(outer,"settlement.skip").arguments[0].getText(),"call.block");
  const wait=only(group,n=>ts.isWhileStatement(n)&&n.expression.getText().includes("inFlight.size > 0"));
  fn("baWait","flights: number","boolean",lower(wait.expression,{"inFlight.size":"flights"}));
  assert.deepEqual(wait.statement.statements.map(compact),["constsettledIndex=awaitPromise.race(inFlight.values())",
    "inFlight.delete(settledIndex)","throwSchedulerFailure()","awaitcommitReady()","throwSchedulerFailure()",
    "if(signal.aborted)aborted=true","awaitfillPool()"]);
  assert.equal(compact(group.body.statements.find(ts.isTryStatement).catchClause.block.statements.at(-1)),"throwschedulerFailure.error");
  write(code.join("\n")+"\n");
};
