// Extract field reads and the writes before delegation on the stock path.
// External calls (lookup, flush, guards, fusion) retain their own effect boundary.
const assert = require("node:assert/strict");

module.exports = ({ts, dsh, decl, only, call, fn, pipe, native, handler}) => {
  const compact = n => n.getText().replace(/\s+/gu, "");
  function execField(node) {
    assert.ok(ts.isPropertyAccessExpression(node) && node.expression.getText() === "exec");
    return JSON.stringify(node.name.text);
  }
  function assigned(statement, rhs) {
    const expr = statement.expression;
    assert.ok(ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.EqualsToken);
    assert.equal(expr.right.getText(),rhs);
    return execField(expr.left);
  }
  const [lookup, noBudget, deadline, saved, replace, around] = handler.statements;
  assert.equal(handler.statements.length,6);
  assert.deepEqual([lookup,noBudget,deadline,saved].map(compact),[
    "consttimeoutMs=ctx.tools.get(exec.name,exec.agent)?.timeoutMs","if(timeoutMs===undefined)returnnext()",
    "usingd=deadline(exec.signal,timeoutMs,TOOL_TIMEOUT)","constupstream=exec.signal",
  ]);
  assert.equal(compact(around.tryBlock.statements[0]),"constresult=awaitnext()");
  fn("wfDeadlineWrites","field: string, budget: boolean","boolean",
    "budget && field === "+assigned(replace,"d.signal"));

  const cp = decl(dsh("session/session-checkpoint-policy/src/index.ts"),"apply");
  const hook = only(cp,n => ts.isCallExpression(n) && n.arguments[0]?.text === "tools/execute");
  assert.deepEqual(hook.arguments[1].body.statements.map(compact),[
    "if(exec.agent===undefined||exec.parent!==undefined)returnnext()","awaitctx.sessions.flush(exec.agent.session)",
    "if(exec.signal.aborted)returnabortedBeforeDispatchResult()","returnnext()",
  ]);
  const [state, absent, wrapper, fuse, signal, cancel, assign, attempt] = native.body.statements;
  assert.deepEqual([state,absent,wrapper,fuse,signal,cancel].map(compact),[
    "conststate=this.cancellationStates.get(exec)",
    "if(state===undefined)thrownewError('toolregistryschedulerinvariantviolated:missingcancellationstate')",
    "constwrapperSignal=exec.signal","constfused=fuseToolSignals(state.callerSignal,wrapperSignal)",
    "constsignal=fused.signal","if(isAborted(signal)){fused.dispose()returntoolAbortedBeforeDispatchResult()}",
  ]);
  fn("wfNativeWrites","field: string","boolean","field === "+assigned(assign,"signal"));
  const [resolve,missing,mark,enter] = attempt.tryBlock.statements;
  const args = call(resolve,"this.resolveExecution").arguments;
  assert.equal(args.length,4);
  assert.equal(compact(missing),"if(!tool)thrownewToolNotFoundError(exec.name)");
  assert.equal(compact(mark),"state.bodyInvoked=true");
  assert.equal(compact(enter),"constreturned=awaittool.execute(exec.arguments,exec)");
  assert.equal(args[2].operatorToken.kind,ts.SyntaxKind.ExclamationEqualsEqualsToken);
  assert.equal(args[2].right.getText(),"undefined");

  const request = call(decl(pipe,"serviceAsk"),"approval.request").arguments[0];
  const property = key => {
    const p = request.properties.filter(n => ts.isPropertyAssignment(n) && n.name.getText() === key);
    assert.equal(p.length,1);
    return execField(p[0].initializer);
  };
  const at = [
    ["request.toolName",property("toolName")],["request.agent",property("agent")],
    ["request.callId",property("callId")],["request.signal",property("signal")],
    ["lookup.name",execField(args[0])],["lookup.agent",execField(args[1])],
    ["lookup.parent",execField(args[2].left)],["lookup.toolSet",execField(args[3])],
    ["execute.args",execField(call(enter,"tool.execute").arguments[0])],
  ];
  fn("wfFieldAt","site: string","string",at.map(([site,key]) =>
    "site === "+JSON.stringify(site)+" ? "+key+" : ").join("")+'""');
};
