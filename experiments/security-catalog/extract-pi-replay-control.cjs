// Lower the pinned second pass to an ordered program. A branch evaluates its
// condition against the current state; continue discards its continuation.
const assert=require("node:assert/strict");
module.exports=function compile({ts,method,close,obj,only,write}){
  const loop=only(method,ts.isForStatement);
  assert.equal(loop.initializer.getText(),"let i = 0");
  assert.equal(loop.condition.getText(),"i < transformed.length");
  assert.equal(loop.incrementor.getText(),"i++");
  const nameMap=new Map([
    ["pendingToolCalls = []","clearPending"],["existingToolResultIds = new Set()","clearSeen"],
    ["pendingToolCalls = toolCalls","setPending"],["result.push(msg)","original"],
    ["existingToolResultIds.add(msg.toolCallId)","addId"],["heldSystemMessages.push(msg)","holdSystem"],
    ["result.push(...heldSystemMessages)","emitHeld"],["heldSystemMessages.length = 0","clearHeld"],
  ]);
  const lets=new Map([["msg","transformed[i]"],["assistantMsg","msg as AssistantMessage"],
    ["toolCalls",'assistantMsg.content.filter((b) => b.type === "toolCall") as ToolCall[]']]);
  function condition(node){
    if(ts.isBinaryExpression(node)&&node.left.getText()==="msg.role"&&
      node.operatorToken.kind===ts.SyntaxKind.EqualsEqualsEqualsToken&&ts.isStringLiteral(node.right)){
      return "(.role "+JSON.stringify(node.right.text)+")";
    }
    const conditions=new Map([['assistantMsg.stopReason === "error" || assistantMsg.stopReason === "aborted"',".dropAssistant"],
      ["pendingToolCalls.length > 0",".pending"],["toolCalls.length > 0",".newCalls"]]);
    assert.ok(conditions.has(node.getText()),node.getText());return conditions.get(node.getText());
  }
  function statement(node,next){
    if(ts.isBlock(node))return Array.from(node.statements).reduceRight((tail,n)=>statement(n,tail),next);
    if(ts.isContinueStatement(node)){assert.equal(node.label,undefined);return ".done";}
    if(ts.isIfStatement(node))return "(.branch "+condition(node.expression)+" "+statement(node.thenStatement,next)+
      " "+(node.elseStatement?statement(node.elseStatement,next):next)+")";
    if(ts.isVariableStatement(node)){
      assert.equal(node.declarationList.declarations.length,1);
      const init=node.declarationList.declarations[0];
      assert.equal(init.initializer.getText(),lets.get(init.name.getText()));return next;
    }
    if(ts.isForOfStatement(node)){
      assert.equal(node.initializer.getText(),"const tc");
      assert.equal(node.expression.getText(),"pendingToolCalls");
      const inner=node.statement.statements;
      assert.equal(inner.length,1);assert.equal(inner[0].expression.getText(),"!existingToolResultIds.has(tc.id)");
      assert.equal(inner[0].elseStatement,undefined);
      const body=inner[0].thenStatement.statements;assert.equal(body.length,1);
      const push=body[0].expression;
      assert.equal(push.expression.getText(),"result.push");
      assert.equal(push.arguments.length,1);assert.equal(push.arguments[0].expression,obj);
      return "(.act .emitMissing "+next+")";
    }
    assert.ok(ts.isExpressionStatement(node),node.getText());
    const expr=node.expression.getText();
    if(expr==="closePendingToolCalls()")return statement(close.initializer.body,next);
    assert.ok(nameMap.has(expr),expr);
    return "(.act ."+nameMap.get(expr)+" "+next+")";
  }
  const out=["namespace HarnessSecurity.PiReplayControl",
    "inductive Guard | role (name : String) | dropAssistant | pending | newCalls",
    "inductive Action | clearPending | clearSeen | setPending | original | addId | holdSystem | emitHeld | clearHeld | emitMissing",
    "inductive Code | done | branch (guard : Guard) (yes no : Code) | act (action : Action) (next : Code)",
    "def perMessage : Code := "+statement(loop.statement,".done"),
    "def finish : Code := "+statement(method.body.statements.at(-2),".done"),
    "end HarnessSecurity.PiReplayControl"];
  write(out.join("\n")+"\n");
};
