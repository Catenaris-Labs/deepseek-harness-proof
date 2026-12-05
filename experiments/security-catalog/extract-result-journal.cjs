// Translate the JSON constructors at the batch/session boundary. Observer
// forwarding uses JS object identity; check both actual argument positions.
module.exports = ({ts, dsh, decl, only, call}) => {
  const assert=require("node:assert/strict");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const batch=dsh("core/tools/src/batch.ts"), msg=dsh("llm/llm/src/message.ts"), pipe=dsh("core/tools/src/pipeline.ts");
  const method=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const finish=method(pipe,"finish"), notify=method(pipe,"notifyResult");
  assert.equal(compact(finish.body.statements.at(-2)),"this.notifyResult(exec,finalResult)");
  assert.equal(compact(finish.body.statements.at(-1)),"returnfinalResult");
  assert.equal(compact(notify.body.statements[0]),"Object.freeze(exec)");
  const dispatch=call(notify,"this.ctx.events.dispatch");
  assert.equal(compact(dispatch.arguments[1]),"[scopeTarget(this.tools,exec.agent),'tools/result',exec,result,]");
  assert.deepEqual(call(notify,"callback").arguments.map(compact),["exec","result"]);
  const make=call(decl(msg,"createToolResultMessage"),"createMessage").arguments[0];
  const fields=(obj,refs)=>obj.properties.map(p=>{
    const v=p.initializer;
    const value=ts.isStringLiteral(v)?"toJson "+JSON.stringify(v.text):
      ts.isObjectLiteralExpression(v)?"Json.mkObj ["+fields(v,refs).join(",")+"]":refs[v.getText()];
    assert.ok(value,v.getText());
    return "("+JSON.stringify(p.name.text)+","+value+")";
  });
  const body=fields(make,{"input.callId":"toJson callId","input.content":"toJson content","input.isError":"toJson failed"});
  const id=call(decl(msg,"createMessage"),"structuredClone").arguments[0].properties;
  assert.deepEqual(id.map(compact),["...input","id:brandString<MessageId>(randomUUID())"]);
  body.push('('+JSON.stringify(id[1].name.text)+',toJson uuid)');
  const commit=method(batch,"commit"), append=call(commit,"agent!.session.append");
  const base=[],optional=[];
  for(const p of append.arguments[1].properties) {
    if(ts.isShorthandPropertyAssignment(p)) {
      assert.ok(["turn","step"].includes(p.name.text)); base.push("("+JSON.stringify(p.name.text)+",toJson "+p.name.text+")");
    } else if(ts.isPropertyAssignment(p)) {
      assert.equal(compact(p.initializer),"createToolResultMessage({callId:block.id,content:result.content,isError:result.isError})");
      base.push("("+JSON.stringify(p.name.text)+",message)");
    } else {
      const c=p.expression,member=c.whenTrue.properties[0];
      assert.equal(compact(c.whenFalse),"{}");
      const variable={"result.error?.info":"info","result.meta!==undefined":"metadata"}[compact(c.condition)];
      assert.ok(variable);assert.equal(member.initializer.getText(),variable==="metadata"?"result.meta":"result.error.info");
      optional.push(variable+".toList.map (fun v => ("+JSON.stringify(member.name.text)+",v))");
    }
  }
  assert.deepEqual(append.arguments[2].properties.map(compact),["surfaceOp:'append'","sourceEventSeqs:[callSeq!]"]);
  assert.equal(compact(call(commit,"this.results.push").arguments[0]),"{callId:block.id,result}");
  const skip=method(batch,"skip").body.statements;
  assert.equal(skip.length,1);
  const skipped=skip[0].expression;
  assert.equal(skipped.expression.getText(),"this.commit");
  assert.equal(compact(skipped.arguments[2]),"this.start(block)");
  function literal(node) {
    if(ts.isObjectLiteralExpression(node))
      return "Json.mkObj ["+node.properties.map(p=>"("+JSON.stringify(p.name.text)+","+literal(p.initializer)+")").join(",")+"]";
    if(ts.isArrayLiteralExpression(node))return "Json.arr #["+node.elements.map(literal).join(",")+"]";
    if(ts.isStringLiteral(node))return "toJson "+JSON.stringify(node.text);
    if(node.kind===ts.SyntaxKind.TrueKeyword)return "toJson true";
    assert.equal(node.getText(),"TOOL_ABORTED_BEFORE_DISPATCH");
    return literal(decl(dsh("core/tools/src/contracts.ts"),node.text).initializer);
  }
  return ["import Lean.Data.Json","namespace HarnessSecurity.ResultJournalFields","open Lean",
    "def message (uuid callId : String) (content : List Json) (failed : Bool) := Json.mkObj ["+body.join(",")+"]",
    "def data (turn step : Nat) (message : Json) (info metadata : Option Json) := Json.mkObj (["+base.join(",")+"] ++ "+optional.join(" ++ ")+")",
    "def skipped : Json := "+literal(skipped.arguments[1]),
    "end HarnessSecurity.ResultJournalFields",""].join("\n");
};
