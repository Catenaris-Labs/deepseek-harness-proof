// Project both passes of transformMessages onto the fields relevant to tool
// result attribution. The entire synthetic JSON record is kept.
const assert=require("node:assert/strict");
module.exports=function replay({ts,tree,decl,only,call,field,write,writeData,writeControl}){
  const method=decl(tree,"transformMessages"), close=decl(method,"closePendingToolCalls");
  const expr=n=>n.getText();
  const same=decl(method,"isSameModel").initializer;
  const subst=(s,bindings)=>Object.entries(bindings).reduce((v,[from,to])=>v.replaceAll(from,to),s);
  const guards=[];
  function collect(n){if(ts.isIfStatement(n))guards.push(n);ts.forEachChild(n,collect);}
  collect(method);
  const select=part=>{const matches=guards.filter(n=>expr(n.expression).includes(part));assert.equal(matches.length,1,part);return matches[0];};
  const skip=select('assistantMsg.stopReason === "error"');
  assert.ok(ts.isContinueStatement(skip.thenStatement.statements[0]));
  const remap=select("normalizedId && normalizedId !== msg.toolCallId");

  assert.ok(guards.some(n=>expr(n.expression)==="!isSameModel && normalizeToolCallId"));
  const set=call(method,"toolCallIdMap.set");
  assert.deepEqual(set.arguments.map(expr),["toolCall.id","normalizedId"]);
  assert.equal(expr(call(method,"toolCallIdMap.get").arguments[0]),"msg.toolCallId");
  const lines=[
    "function replaySame(provider: string, api: string, modelId: string, destProvider: string, destApi: string, destId: string): boolean { return "+
      subst(expr(same),{"assistantMsg.provider":"provider","assistantMsg.api":"api","assistantMsg.model":"modelId",
        "model.provider":"destProvider","model.api":"destApi","model.id":"destId"})+"; }",
    "function replayDrop(stop: string): boolean { return "+expr(skip.expression).replaceAll("assistantMsg.stopReason","stop")+"; }",
    "function replayMapResult(mapped: string, original: string): boolean { return "+
      subst(expr(remap.expression),{"normalizedId &&":"mapped !== '' &&","normalizedId !== msg.toolCallId":"mapped !== original"})+"; }",
  ];
  const asst=only(method,n=>ts.isIfStatement(n)&&expr(n.expression)==='msg.role === "assistant"'&&n.thenStatement.statements.some(s=>s.getText()==="closePendingToolCalls();"));
  assert.equal(asst.thenStatement.statements[0].getText(),"closePendingToolCalls();");
  assert.equal(expr(decl(asst,"toolCalls").initializer.expression),'assistantMsg.content.filter((b) => b.type === "toolCall")');
  assert.ok(asst.getText().includes("existingToolResultIds.add(msg.toolCallId)"));
  assert.equal(method.body.statements.at(-2).getText(),"closePendingToolCalls();");
  assert.deepEqual(close.initializer.body.statements.slice(-2).map(expr),["result.push(...heldSystemMessages);","heldSystemMessages.length = 0;"]);
  const obj=only(close,n=>ts.isObjectLiteralExpression(n)&&n.properties.some(p=>p.name.text==="isError"));
  require("./extract-pi-replay-control.cjs")({ts,method,close,obj,only,write:writeControl});
  function value(n){
    const bindings={"tc.id":"callId","tc.name":"tool","Date.now()":"stamp"};
    if(Object.hasOwn(bindings,expr(n)))return "(toJson "+bindings[expr(n)]+")";
    if(ts.isStringLiteral(n))return "(toJson "+JSON.stringify(n.text)+")";
    if(n.kind===ts.SyntaxKind.TrueKeyword)return "(toJson true)";
    if(ts.isArrayLiteralExpression(n))return "(Json.arr #["+n.elements.map(value).join(",")+"])";
    assert.ok(ts.isObjectLiteralExpression(n),"unexpected synthetic value "+expr(n));
    return "(Json.mkObj ["+n.properties.map(p=>"("+JSON.stringify(p.name.text)+","+value(p.initializer)+")").join(",")+"])";
  }
  write(lines.join("\n")+"\n");
  writeData("import Lean.Data.Json\nnamespace HarnessSecurity.PiReplayData\nopen Lean\n"+
    "def missingResult (callId tool : String) (stamp : Nat) : Json := "+value(obj)+"\nend HarnessSecurity.PiReplayData\n");
};
