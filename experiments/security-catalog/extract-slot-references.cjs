const assert=require("node:assert/strict");
module.exports=function({ts,dsh,decl,only,call,lower,write}) {
  const tree=dsh("core/tools/src/batch.ts"),group=decl(tree,"runGroup"),ready=decl(group,"commitReady");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const loop=only(ready,ts.isWhileStatement), statements=loop.statement.statements;
  assert.deepEqual(statements.map(compact),["constslot=slots[committed]","if(slot===undefined)break","constcall=group[committed]",
    "constresult=awaitpipeline.complete(slot.exec,slot)","settlement.commit(call!.block,result,callSeqs[committed])",
    "concluded||=result.concludesTurn===true","committed++"]);
  const start=decl(group,"startCall").initializer;
  assert.equal(compact(call(start,"settlement.start").parent),"callSeqs[index]=settlement.start(call.block)");
  const assignments=[];
  function visit(n){if(ts.isBinaryExpression(n)&&compact(n.left)==="slots[index]")assignments.push(compact(n.right));ts.forEachChild(n,visit);}
  visit(start);
  assert.deepEqual(assignments,["{...outcome,exec:prepared.exec}","prepared"]);
  const settle=only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text==="BatchSettlement");
  const begin=decl(settle,"start"),commit=decl(settle,"commit"),skip=decl(settle,"skip");
  const emit=call(begin,"agent!.session.append"),end=call(commit,"agent!.session.append");
  assert.equal(compact(emit.parent),compact(emit)+".seq");
  assert.equal(compact(emit.arguments[1]),"{turn,step,callId:block.id,name:block.name,arguments:block.arguments,}");
  assert.equal(call(commit,"createToolResultMessage").arguments[0].getText().replace(/\s/g,""),
    "{callId:block.id,content:result.content,isError:result.isError}");
  assert.equal(compact(end.arguments[2].properties.at(-1)),"sourceEventSeqs:[callSeq!]");
  assert.equal(compact(call(skip,"this.commit").arguments.at(-1)),"this.start(block)");
  assert.equal(compact(call(decl(dsh("llm/llm/src/message.ts"),"createToolResultMessage"),"createMessage").arguments[0]),
    "{role:'tool',source:{kind:'tool',callId:input.callId},toolCallId:input.callId,content:input.content,isError:input.isError,}");
  const code=[];
  function fn(n,args,ty,v){code.push("function "+n+"("+args+"): "+ty+" { return "+v+"; }");}
  fn("srCallTag","","string",emit.arguments[0].getText());fn("srResultTag","","string",end.arguments[0].getText());
  fn("srReadsSlot","cursor: number, width: number","boolean",lower(loop.expression,{"committed":"cursor","group.length":"width"}));
  fn("srWait","ready: boolean","boolean",lower(statements[1].expression,{"slot === undefined":"!ready"}));
  fn("srSkipStartLog","logging: boolean","boolean",lower(begin.body.statements[0].expression,{"this.input.log === undefined":"!logging"}));
  fn("srLogResult","logging: boolean","boolean",lower(commit.body.statements[0].expression,{"this.input.log !== undefined":"logging"}));
  write(code.join("\n")+"\n");
};
