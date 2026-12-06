// Extract the two reads of a result object separately. The extension runner
// selects the object, then the agent loop inspects it after an await.
const assert = require("node:assert/strict");
module.exports = function policy({ts,pi,decl,only,call,lower}) {
  const runner=pi("coding-agent/src/core/extensions/runner.ts");
  const session=decl(pi("coding-agent/src/core/agent-session.ts"),"_beforeToolCall");
  const prep=decl(pi("agent/src/agent-loop.ts"),"prepareToolCall");
  const snapshot=decl(runner,"snapshotEventHandlers");
  assert.equal(snapshot.body.statements[0].expression.getText(),
    "extensions.map((ext) => ({ ext, handlers: ext.handlers.get(event)?.slice() ?? [] }))");
  const has=decl(runner,"hasHandlers").body.statements;
  assert.equal(has[0].expression.getText(),"this.extensions");
  assert.equal(decl(has[0],"handlers").initializer.getText(),"ext.handlers.get(eventType)");
  const detected=has[0].statement.statements[1];
  assert.equal(detected.thenStatement.statements[0].getText(),"return true;");
  assert.equal(has[1].getText(),"return false;");
  const emit=decl(runner,"emitToolCall").body.statements;
  assert.equal(emit.length,4);
  assert.equal(emit[0].getText(),"const ctx = this.createContext();");
  assert.equal(emit[1].declarationList.declarations[0].initializer,undefined);
  assert.equal(emit[2].expression.getText(),'snapshotEventHandlers(this.extensions, "tool_call")');
  const inner=emit[2].statement.statements[0];
  assert.equal(inner.expression.getText(),"handlers");
  const [invoke,respond]=inner.statement.statements;
  assert.equal(decl(invoke,"handlerResult").initializer.getText(),"await handler(event, ctx)");
  assert.equal(respond.expression.getText(),"handlerResult");
  const [assign,stop]=respond.thenStatement.statements;
  assert.equal(assign.getText(),"result = handlerResult as ToolCallEventResult;");
  assert.equal(stop.thenStatement.statements[0].getText(),"return result;");
  assert.equal(emit[3].getText(),"return result;");
  const [bind,early,guarded]=session.body.statements;
  assert.equal(bind.getText(),"const runner = this._extensionRunner;");
  assert.equal(early.thenStatement.statements[0].getText(),"return undefined;");
  const event=call(guarded.tryBlock,"runner.emitToolCall").arguments[0];
  assert.deepEqual(event.properties.map(x=>x.getText()),['type: "tool_call"',"toolName: toolCall.name",
    "toolCallId: toolCall.id","...(parentToolCallId ? { parentToolCallId } : {})","input: args as Record<string, unknown>"]);
  assert.ok(ts.isAwaitExpression(guarded.tryBlock.statements[0].expression));
  const [err,other]=guarded.catchClause.block.statements;
  assert.ok(ts.isThrowStatement(err.thenStatement.statements[0])&&ts.isThrowStatement(other));
  const policyRead=only(prep,n=>ts.isIfStatement(n)&&n.expression.getText()==="beforeResult?.block");
  const stock=pi("coding-agent/src/extensions/mcp/index.ts");
  const hook=only(stock,n=>ts.isCallExpression(n)&&n.expression.getText()==="pi.on"&&n.arguments[0].text==="tool_call").arguments[1];
  const body=hook.body.statements;
  assert.equal(body.length,8);
  for (const i of [1,3]) assert.equal(body[i].thenStatement.getText(),"return;");
  assert.equal(body[7].getText(),"await waitForServers(waiting, ctx.signal);");
  // Ignore returns inside nested predicates. Every return from the hook
  // itself must be a bare return. Normal fall-through also yields undefined.
  const returns=[];
  function walk(n) {
    if(ts.isFunctionLike(n))return;
    if(ts.isReturnStatement(n))returns.push(n);
    ts.forEachChild(n,walk);
  }
  walk(hook.body);
  assert.deepEqual(returns,[body[1].thenStatement,body[3].thenStatement]);
  const bool=(name,params,expr,subs)=>"function "+name+"("+params+"): boolean { return "+lower(expr,subs)+"; }";
  return [
    bool("policyHandlers","present: boolean, nonempty: boolean",detected.expression,
      {"handlers.length > 0":"nonempty","handlers":"present"}),
    bool("policySkip","registered: boolean",early.expression,{'runner.hasHandlers("tool_call")':"registered"}),
    "function policyHandlerStage(truthy: boolean, blocked: boolean): string {",
    "  if ("+lower(respond.expression,{"handlerResult":"truthy"})+") {",
    "    if ("+lower(stop.expression,{"result.block":"blocked"})+") return 'stop';",
    "    return 'replace';",
    "  }",
    "  return 'keep';",
    "}",
    bool("policyDeny","blocked: boolean",policyRead.expression,{"beforeResult?.block":"blocked"}),
    bool("policyNoTool","found: boolean",body[1].expression,{"tool":"found"}),
    bool("policyNoReady","empty: boolean",body[3].expression,{"readyServers.length === 0":"empty"}),
  ].join("\n")+"\n";
};
