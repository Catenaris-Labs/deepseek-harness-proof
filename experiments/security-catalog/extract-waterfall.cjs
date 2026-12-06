const assert = require("node:assert/strict");
module.exports = function extract({ts,source,dsh,decl,only,call,lower,write}) {
  const tree=source("dsh:vendor/cordis/src/events.ts");
  const service=only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text==="EventsService");
  const method=name=>only(service,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const waterfall=method("waterfall"), resolve=method("_resolve");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const dispatch=decl(waterfall,"dispatch").initializer.body;
  const next=decl(dispatch,"next").initializer.body;
  const code=[];
  const fn=(name,params,type,value)=>code.push("function "+name+"("+params+"): "+type+" { return "+value+"; }");
  assert.equal(compact(waterfall.body.statements[0]),"const[thisArg,callbacks]=this._resolve('waterfall',args)");
  assert.equal(decl(waterfall,"inner").initializer.getText(),"args.pop()");
  assert.equal(compact(waterfall.body.statements.at(-1)),"returndispatch()");
  assert.equal(decl(dispatch,"callback").initializer.getText(),"callbacks.shift()");
  const exhausted=dispatch.statements[1];
  assert.equal(compact(exhausted.thenStatement),"returninner()");
  fn("wfAtInner","present: boolean","boolean",lower(exhausted.expression,{callback:"present"}));
  fn("wfInitial","","boolean",decl(dispatch,"called").initializer.getText());
  assert.equal(next.statements.length,3);
  assert.ok(ts.isIfStatement(next.statements[0]) && ts.isThrowStatement(next.statements[0].thenStatement));
  assert.equal(next.statements[0].thenStatement.expression.expression.getText(),"Error");
  fn("wfReject","called: boolean","boolean",next.statements[0].expression.getText());
  fn("wfRepeatMessage","","string",next.statements[0].thenStatement.expression.arguments[0].getText());
  assert.equal(next.statements[1].expression.left.getText(),"called");
  assert.equal(next.statements[1].expression.operatorToken.kind,ts.SyntaxKind.EqualsToken);
  fn("wfMark","","boolean",next.statements[1].expression.right.getText());
  assert.equal(compact(next.statements[2]),"returndispatch()");
  assert.equal(compact(dispatch.statements.at(-1)),"returnReflect.apply(callback,thisArg,[...args,next])");
  const select=only(resolve,n=>ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text==="filter");
  assert.equal(compact(select.expression.expression),"(this._hooks[name]||[])");
  const cond=select.arguments[0].body;
  fn("wfSelect","global: boolean, hasFilter: boolean, accepts: boolean","boolean",
    lower(cond,{"hook.global":"global","!filter":"!hasFilter","filter.call(thisArg, hook.ctx)":"accepts"}));
  const term=dsh("terminal/terminal-bash/src/index.ts");
  const observe=call(decl(term,"ensureSandboxModeFence"),"owner.ctx.on");
  assert.equal(observe.arguments[0].text,"internal/dispatch");
  const guard=observe.arguments[1].body.statements[0];
  assert.ok(ts.isReturnStatement(guard.thenStatement));
  fn("wfObserverSkips","eventName: string","boolean",guard.expression.getText());
  const timeout=dsh("guard/timeout-policy/src/index.ts");
  const handler=call(decl(timeout,"apply"),"ctx.on").arguments[1].body;
  const [lookup,noBudget,create]=handler.statements;
  assert.equal(compact(lookup),"consttimeoutMs=ctx.tools.get(exec.name,exec.agent)?.timeoutMs");
  fn("wfNoDeadline","hasBudget: boolean","boolean",lower(noBudget.expression,{"timeoutMs === undefined":"!hasBudget"}));
  assert.equal(compact(noBudget.thenStatement),"returnnext()");
  assert.equal(compact(create),"usingd=deadline(exec.signal,timeoutMs,TOOL_TIMEOUT)");
  const around=only(handler,ts.isTryStatement);
  assert.equal(compact(around.tryBlock.statements[0]),"constresult=awaitnext()");
  assert.equal(compact(around.finallyBlock),"{exec.signal=upstream}");
  const batch=dsh("core/tools/src/batch.ts"), group=decl(batch,"runGroup");
  const start=decl(group,"startCall").initializer.body;
  const branches=only(start,ts.isSwitchStatement);
  assert.equal(branches.expression.getText(),"prepared.kind");
  const send=call(start,"pipeline.dispatch");
  assert.equal(send.arguments[0].getText(),"prepared.exec");
  const arm=branches.caseBlock.clauses.find(c=>c.pos<=send.pos&&send.end<=c.end);
  assert.equal(arm.expression.text,"dispatch");
  assert.equal(start.statements.at(-1),branches);
  const [launch,track,exit] = arm.statements[0].statements;
  assert.equal(arm.statements[0].statements.length,3);
  assert.equal(launch.declarationList.declarations[0].initializer.expression.expression,send);
  assert.equal(compact(track),"inFlight.set(index,promise)");
  assert.ok(ts.isBreakStatement(exit));
  assert.deepEqual(branches.caseBlock.clauses.filter(ts.isCaseClause).map(c=>c.expression.text),["dispatch","post-result","final-result"]);
  fn("wfDispatchArm","kind: string","boolean","kind === "+arm.expression.getText());
  const pipe=dsh("core/tools/src/pipeline.ts");
  const w=call(decl(pipe,"dispatch"),"this.ctx.waterfall");
  assert.equal(w.arguments[1].text,"tools/execute");
  assert.equal(compact(w.arguments.at(-1)),"()=>this.dispatchToolBody(mutableExec)");
  const native=decl(pipe,"dispatchToolBody");
  assert.equal(compact(call(native,"tool.execute")),"tool.execute(exec.arguments,exec)");
  // Track the object reference across function-local scopes. Each substitution
  // represents a call argument, return field, or erased TypeScript cast.
  const prepare = decl(pipe,"prepare");
  const [created, early, preparedBinding] = prepare.body.statements;
  assert.equal(compact(created),"constcreated=this.createExecution(input)");
  assert.equal(compact(early),"if(created.kind!=='ready')returncreated");
  assert.equal(compact(preparedBinding),"constexec=created.exec");
  const finish = only(prepare,ts.isTryStatement).tryBlock.statements.at(-1);
  assert.equal(compact(finish),"return{kind:'dispatch',exec}");
  const forwarded = finish.expression.properties[1];
  assert.ok(ts.isShorthandPropertyAssignment(forwarded));
  const prepared = decl(start,"prepared");
  assert.equal(compact(prepared.initializer),"awaitpipeline.prepare(call.exec)");
  assert.equal(compact(start.statements[start.statements.indexOf(branches)-1]),"throwSchedulerFailure()");
  const wrapper = decl(pipe,"dispatch");
  const mutable = decl(wrapper,"mutableExec");
  assert.equal(compact(mutable.parent.parent),"constmutableExec=execasMutableToolRunContext");
  assert.equal(w.arguments[2].getText(),mutable.name.getText());
  assert.deepEqual([wrapper.parameters[0].name.getText(),native.parameters[0].name.getText()],["exec","exec"]);
  assert.equal(w.arguments.length,4);
  assert.equal(w.arguments[3].parameters.length,0);
  assert.equal(next.parent.parameters.length,0);
  assert.equal(dispatch.parent.parameters.length,0);
  const callbackArg = w.arguments[3].body.arguments[0];
  const bodyArg = call(native,"tool.execute").arguments[1];
  code.push("function wfBodyExecution(createdRef: string): string {",
    "  const preparedBinding = "+lower(decl(preparedBinding,"exec").initializer,{"created.exec":"createdRef"})+";",
    "  const returnedRef = "+lower(forwarded.name,{exec:"preparedBinding"})+";",
    "  const dispatchRef = "+lower(send.arguments[0],{"prepared.exec":"returnedRef"})+";",
    "  const capturedRef = "+lower(mutable.initializer.expression,{exec:"dispatchRef"})+";",
    "  const nativeRef = "+lower(callbackArg,{mutableExec:"capturedRef"})+";",
    "  return "+lower(bodyArg,{exec:"nativeRef"})+";", "}");
  require("./extract-stock-fields.cjs")({ts,dsh,decl,only,call,fn,pipe,native,handler});
  write(code.join("\n")+"\n");
};
