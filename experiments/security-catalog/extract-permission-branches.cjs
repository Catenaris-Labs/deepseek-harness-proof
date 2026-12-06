// Read pinned upstream ASTs directly. Only the listed observation leaves and
// control constructors are supported. The LemmaScript input is not used here.
const assert=require("node:assert/strict");
module.exports=({ts,dsh,pi,decl,only})=>{
  const text=n=>n.getText();
  const atom=name=>["atom",name];
  function guard(n,leaves){
    if(Object.hasOwn(leaves,text(n)))return leaves[text(n)];
    if(ts.isParenthesizedExpression(n))return guard(n.expression,leaves);
    if(ts.isPrefixUnaryExpression(n)&&n.operator===ts.SyntaxKind.ExclamationToken)
      return ["neg",guard(n.operand,leaves)];
    if(ts.isBinaryExpression(n)){
      const op=new Map([[ts.SyntaxKind.AmpersandAmpersandToken,"both"],[ts.SyntaxKind.BarBarToken,"either"]]).get(n.operatorToken.kind);
      if(op)return [op,guard(n.left,leaves),guard(n.right,leaves)];
    }
    if(ts.isConditionalExpression(n))return ["choose",guard(n.condition,leaves),guard(n.whenTrue,leaves),guard(n.whenFalse,leaves)];
    throw Error("unmapped permission guard: "+text(n));
  }
  function returned(branch,erased=[]){
    const stmts=ts.isBlock(branch)?branch.statements:[branch];
    assert.deepEqual(stmts.slice(0,-1).map(text),erased);
    const last=stmts.at(-1);
    assert.ok(ts.isReturnStatement(last)&&ts.isObjectLiteralExpression(last.expression));
    assert.ok(last.expression.properties.every(p=>!ts.isSpreadAssignment(p)));
    const fields=last.expression.properties.filter(p=>p.name.getText()==="kind");
    assert.equal(fields.length,1);
    const tag=fields[0].initializer;
    assert.ok(ts.isStringLiteral(tag));
    return ["ret",tag.text];
  }
  const decisions=(branches,leaves,last,erased=new Map())=>branches.reduceRight((rest,st)=>{
    assert.ok(ts.isIfStatement(st)&&!st.elseStatement);
    return ["branch",guard(st.expression,leaves),returned(st.thenStatement,erased.get(st)),rest];
  },last);
  const pipeline=dsh("core/tools/src/pipeline.ts");
  const tr=only(decl(pipeline,"prepare"),ts.isTryStatement);
  const stmts=tr.tryBlock.statements;
  const resolution=decl(tr.tryBlock,"askResolution").initializer;
  assert.ok(ts.isConditionalExpression(resolution));
  assert.equal(resolution.whenTrue.getText(),"await this.serviceAsk(exec, gate)");
  assert.deepEqual(resolution.whenFalse.properties.map(text),["decision: gate","approvalCancelled: false"]);
  const chooseApproval=["branch",guard(resolution.condition,{"gate.kind === 'ask'":atom("ask")}),["ret",true],["ret",false]];
  const i=stmts.findIndex(s=>s.getText()==="const { decision } = askResolution");
  assert.ok(i>=0);
  const [ask,cancel,bind,denied,late,done]=stmts.slice(i+1);
  assert.equal(stmts.length,i+7);
  const declaration=decl(bind,"denial");
  // Fuse an eager binding with its immediately following, single use as a
  // guard. Reads used to render the denial payload occur after that decision.
  assert.equal(denied.expression.getText(),"denial !== undefined");
  const value=guard(declaration.initializer,{
    "decision.kind === 'allow'":atom("allow"),
    "this.tools.checkGuards(exec)":atom("guardDenied"),
    "decision":["lit",true],
  });
  const lateBranch=decisions([late],{"this.callerCancelled(exec)":atom("callerLate")},returned(done));
  const dshBody=decisions([ask,cancel,denied],{
    "this.callerCancelled(exec)":atom("callerAtAsk"),
    "askResolution.approvalCancelled":atom("approvalCancelled"),
    "decision.kind === 'cancel'":atom("cancel"),
    "denial !== undefined":value,
  },lateBranch,new Map([[denied,["const { reason: denialReason, info: denialInfo } = denial"]]]));

  // Project the native callback up to the first call of the resolved tool.
  // Effects after this point cannot change whether entry already occurred.
  const native = decl(pipeline, "dispatchToolBody");
  const [state, missingState, wrapper, fusion, signal, cancelled, assignSignal, attempt] = native.body.statements;
  assert.equal(native.body.statements.length, 8);
  assert.deepEqual([state,wrapper,fusion,signal,assignSignal].map(text), [
    "const state = this.cancellationStates.get(exec)", "const wrapperSignal = exec.signal",
    "const fused = fuseToolSignals(state.callerSignal, wrapperSignal)", "const signal = fused.signal",
    "exec.signal = signal",
  ]);
  const [resolve, missingTool, mark, invoke] = attempt.tryBlock.statements;
  assert.deepEqual([resolve,mark,invoke].map(text), [
    "const tool = this.resolveExecution(exec.name, exec.agent, exec.parent !== undefined, exec.toolSet)",
    "state.bodyInvoked = true", "const returned = await tool.execute(exec.arguments, exec)",
  ]);
  assert.equal(only(native, n => ts.isCallExpression(n) && text(n.expression) === "tool.execute"),
    decl(invoke, "returned").initializer.expression);
  assert.equal(text(missingState.thenStatement),
    "throw new Error('tool registry scheduler invariant violated: missing cancellation state')");
  assert.deepEqual(cancelled.thenStatement.statements.map(text),
    ["fused.dispose()", "return toolAbortedBeforeDispatchResult()"]);
  assert.equal(text(missingTool.thenStatement), "throw new ToolNotFoundError(exec.name)");
  const nativeLeaves = {"state === undefined": atom("missingState"), "isAborted(signal)": atom("aborted"), tool: atom("found")};
  const nativeEntry = [missingState, cancelled, missingTool].reduceRight((next, statement) => {
    assert.ok(ts.isIfStatement(statement) && !statement.elseStatement);
    return ["branch", guard(statement.expression, nativeLeaves), ["ret", false], next];
  }, ["ret", true]);

  const prep=decl(pi("agent/src/agent-loop.ts"),"prepareToolCall");
  const hook=only(prep,n=>ts.isIfStatement(n)&&text(n.expression)==="config.beforeToolCall");
  const after=hook.thenStatement.statements;
  assert.equal(after.length,3);
  const [materialize,terminate]=after[2].thenStatement.statements;
  assert.equal(materialize.getText(),'const result = createErrorToolResult(beforeResult.reason || "Tool execution was blocked");');
  assert.equal(terminate.expression.getText(),"beforeResult.terminate === true");
  assert.deepEqual(terminate.thenStatement.statements.map(text),["result.terminate = true;"]);
  assert.ok(!terminate.elseStatement);
  const piBody=decisions(after.slice(1),{"signal?.aborted":atom("aborted"),"beforeResult?.block":atom("blocked")},
    returned(hook.parent.statements.at(-1)),new Map([[after[2],[text(materialize),text(terminate)]]]));
  const runner=decl(pi("coding-agent/src/core/nested-tool-calls.ts"),"execute");
  const queue=["branch",guard(decl(runner,"exclusive").initializer,{
    "scope.holdsQueue":atom("held"),"this.host.isSequential()":atom("global"),
    'this.host.getTools().find((tool) => tool.name === name)?.executionMode === "sequential"':atom("tool"),
  }),["ret",true],["ret",false]];
  const handlers=decl(pi("coding-agent/src/core/extensions/runner.ts"),"emitToolCall");
  const respond=only(handlers,n=>ts.isIfStatement(n)&&text(n.expression)==="handlerResult");
  const [assign,stop]=respond.thenStatement.statements;
  assert.equal(respond.thenStatement.statements.length,2);
  assert.equal(assign.getText(),"result = handlerResult as ToolCallEventResult;");
  assert.deepEqual(stop.thenStatement.statements.map(text),["return result;"]);
  assert.ok(!respond.elseStatement&&!stop.elseStatement);
  const policy=["branch",guard(respond.expression,{handlerResult:atom("truthy")}),
    ["branch",guard(stop.expression,{"result.block":atom("blocked")}),["ret","stop"],["ret","replace"]],["ret","keep"]];
  const emit=x=>Array.isArray(x)?"(."+x[0]+" "+x.slice(1).map(emit).join(" ")+")":JSON.stringify(x);
  return ["import BranchSemantics","namespace HarnessSecurity.PermissionBranchAST","open BranchSemantics",
    ...[["chooseApproval","Bool",chooseApproval],["dshAfterResolution","String",dshBody],["dshNativeEntry","Bool",nativeEntry],["dshCatch","String",returned(tr.catchClause.block)],
      ["piAfterHook","String",piBody],["piCatch","String",returned(only(prep,ts.isCatchClause).block)],
      ["piQueue","Bool",queue],["piHandler","String",policy]].map(([name,type,p])=>"def "+name+" : Source "+type+" := "+emit(p)),
    "end HarnessSecurity.PermissionBranchAST",""].join("\n");
};
