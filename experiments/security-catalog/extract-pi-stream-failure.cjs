const assert = require("node:assert/strict");
module.exports = function extractStreamFailure({pi,ts,decl,only}) {
  for (const file of ["ai/src/utils/streaming-json.ts","ai/src/utils/json-parse.ts"]) pi(file);
  const shared = decl(pi("ai/src/api/openai-responses-shared.ts"), "processResponsesStream");
  const api = pi("ai/src/api/openai-responses.ts");
  const catcher = only(api,n => ts.isCatchClause(n) && n.block.getText().includes("formatProviderError("));
  const tryBlock = catcher.parent.tryBlock;
  function guard(node, condition) {
    return only(node, n => ts.isIfStatement(n) && n.expression.getText() === condition);
  }
  function thrown(node) {
    return only(node.thenStatement ?? node,ts.isThrowStatement).expression.arguments[0];
  }
  function line(fn, args, value) {
    return "function "+fn+"("+args+"): string { return "+value+"; }";
  }
  const failed = guard(shared,'event.type === "response.failed"');
  const failedExpr = decl(failed,"msg").initializer.getText()
    .replace(/error\.code \|\| "unknown"/g,'code !== "" ? code : "unknown"')
    .replace(/error\.message \|\| "no message"/g,'message !== "" ? message : "no message"')
    .replace("details?.reason",'reason !== ""').replace("details.reason","reason");
  const typedError = thrown(guard(shared,'event.type === "error"')).left.getText()
    .replace("event.code","code").replace("event.message","message");
  // Check each allocation and deletion behind the manual Map/Set model.
  function has(node, ...parts) {
    const text=node.getText().replace(/\s+/g,"");
    for (const part of parts) assert.ok(text.includes(part),part);
  }
  const create=decl(shared,"createSlot");
  for(const type of ["message","reasoning","function_call","custom_tool_call"]){
    const branch=guard(create,'item.type === "'+type+'"').thenStatement;
    has(branch,"output.content.push(block)","outputSlots.set(outputIndex,slot)");
    assert.equal(branch.getText().includes("unfinishedToolCalls.add(block)"),type.endsWith("call"));
  }
  has(decl(shared,"getOrCreateSlot"),"outputSlots.get(outputIndex)??createSlot(outputIndex,item)");
  const close=guard(shared,'event.type === "response.output_item.done"').thenStatement;
  has(close,"constslot=getOrCreateSlot(event.output_index,item)");
  for(const kind of ["json","custom"]){
    const closing=only(close,n=>ts.isIfStatement(n)&&n.expression.getText().endsWith('slot.input.kind === "'+kind+'"'));
    has(closing.thenStatement,"unfinishedToolCalls.delete(slot.block)","outputSlots.delete(event.output_index)");
  }
  const eof = guard(shared,"!sawTerminalResponseEvent");
  const unfinished = guard(shared,'output.stopReason === "toolUse"');
  const incomplete = thrown(unfinished).getText().replace("toolCall.name","name").replace("toolCall.id","id");
  const aborted = guard(tryBlock,"options?.signal?.aborted"), pending = guard(tryBlock,'output.stopReason === "pending"');
  const stopped = guard(tryBlock,'output.stopReason === "aborted" || output.stopReason === "error"');
  assert.ok(eof.end <= unfinished.pos && aborted.end <= pending.pos && pending.end <= stopped.pos);
  assert.equal(only(unfinished,ts.isForOfStatement).expression.getText(),"unfinishedToolCalls");
  assert.equal(thrown(stopped).left.getText(),"output.errorMessage");
  assert.equal(thrown(failed).getText(),"msg");
  const outputUses = [];
  function visit(n) {
    if (ts.isIdentifier(n) && n.text === "output") outputUses.push(n.parent.getText());
    ts.forEachChild(n,visit);
  }
  visit(catcher.block);
  assert.deepEqual(outputUses,["output.stopReason","output.errorMessage","output.errorMessage","output.errorMessage","output.stopReason","error: output"]);
  const loop = decl(pi("agent/src/agent-loop.ts"),"runLoop");
  const early = guard(loop,'message.stopReason === "error" || message.stopReason === "aborted"');
  assert.ok(ts.isReturnStatement(early.thenStatement.statements.at(-1)));
  assert.ok(early.end <= decl(loop,"toolCalls").pos);
  return [
    line("piStreamFailed","error: boolean,code: string,message: string,reason: string",failedExpr),
    line("piStreamEventError","code: string,message: string",typedError),
    line("piStreamUnfinished","name: string,id: string",incomplete),
    line("piStreamEof","",thrown(eof).getText()), line("piStreamAbort","",thrown(aborted).getText()),
    line("piStreamPending","",thrown(pending).getText()),line("piStreamUnknown","",thrown(stopped).right.getText()),
    line("piStreamExit","saw: boolean,reason: string,unfinished: boolean,aborted: boolean",
      '!saw ? "eof" : ('+unfinished.expression.getText().replace("output.stopReason","reason")+
      ' && unfinished) ? "unfinished" : aborted ? "aborted" : '+pending.expression.getText().replace("output.stopReason","reason")+
      ' ? "pending" : ('+stopped.expression.getText().replaceAll("output.stopReason","reason")+') ? "failed" : "done"')
  ].join("\n")+"\n";
};