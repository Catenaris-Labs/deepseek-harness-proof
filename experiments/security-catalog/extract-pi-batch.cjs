// Lower the runLoop branch predicates with LemmaScript. Array iteration,
// promise fulfillment by input index, and awaited sink callbacks are modeled
// in PiBatch.lean. Fail extraction if their source wiring changes.
const assert = require("node:assert/strict");
module.exports = function extract({ts, loop, decl, only, field, call, write, writeData}) {
  const source = n => n.getText();
  const loops = (method, name) => only(method, n => ts.isForOfStatement(n) && source(n.expression) === name);
  const runner = decl(loop, "runLoop");
  const stop = only(runner, n => ts.isIfStatement(n) && source(n.expression).includes('message.stopReason === "error"'));
  assert.ok(ts.isReturnStatement(stop.thenStatement.statements.at(-1)));
  const dispatch = decl(runner, "executedToolBatch").initializer;
  assert.ok(ts.isConditionalExpression(dispatch));
  assert.equal(source(dispatch.whenTrue.expression.expression), "failToolCallsFromTruncatedMessage");
  assert.equal(source(dispatch.whenFalse.expression.expression), "executeToolCalls");
  assert.equal(source(decl(runner, "toolCalls").initializer), 'message.content.filter((c) => c.type === "toolCall")');
  const batch = decl(loop, "executeToolCalls");
  const route = only(batch, ts.isIfStatement);
  assert.equal(source(route.thenStatement.statements[0].expression.expression), "executeToolCallsSequential");
  assert.equal(source(batch.body.statements.at(-1).expression.expression), "executeToolCallsParallel");
  assert.equal(source(decl(batch, "hasSequentialToolCall").initializer.arguments[0].body),
    'currentContext.tools?.find((t) => t.name === tc.name)?.executionMode === "sequential"');
  write([
    'function batchStops(stop: string): boolean { return '+source(stop.expression).replaceAll('message.stopReason','stop')+'; }',
    'function batchTruncated(stop: string): boolean { return '+source(dispatch.condition).replaceAll('message.stopReason','stop')+'; }',
    'function batchSequential(mode: string, hasSequential: boolean): boolean { return '+source(route.expression)
      .replace('config.toolExecution','mode').replace('hasSequentialToolCall','hasSequential')+'; }',
  ].join('\n')+'\n');

  function checkPublication(block) {
    const msg = decl(block,"toolResultMessage");
    assert.equal(source(msg.initializer),"createToolResultMessage(finalized)");
    const emit = call(block,"emitToolResultMessage"), push = call(block,"messages.push");
    assert.ok(ts.isAwaitExpression(emit.parent));
    assert.deepEqual(emit.arguments.map(source),["toolResultMessage","emit"]);
    assert.deepEqual(push.arguments.map(source),["toolResultMessage"]);
    assert.ok(msg.end < emit.pos && emit.end < push.pos);
  }
  for (const name of ["executeToolCallsSequential","failToolCallsFromTruncatedMessage"]) {
    const f = decl(loop,name);
    checkPublication(loops(f,"toolCalls"));
    assert.ok(f.body.statements.at(-1).expression.properties.some(p=>ts.isShorthandPropertyAssignment(p) && source(p.name)==="messages"));
  }
  const inlineCall=obj=>obj.properties.some(p=>ts.isShorthandPropertyAssignment(p) && source(p.name)==="toolCall");
  const serialLoop=loops(decl(loop,"executeToolCallsSequential"),"toolCalls");
  const serialBranch=only(serialLoop,n=>ts.isIfStatement(n) && source(n.expression)==='preparation.kind === "immediate"');
  assert.ok(inlineCall(serialBranch.thenStatement.statements[0].expression.right));
  const truncatedLoop=loops(decl(loop,"failToolCallsFromTruncatedMessage"),"toolCalls");
  assert.ok(inlineCall(decl(truncatedLoop,"finalized").initializer));
  const slotFinalizer=site=>{
    assert.equal(source(call(site,"prepareToolCall").arguments[2]),"toolCall");
    assert.equal(source(call(site,"executePreparedToolCall").arguments[0]),"preparation");
    assert.equal(source(call(site,"finalizeExecutedToolCall").arguments[2]),"preparation");
    assert.equal(source(call(site,"finalizeExecutedToolCall").arguments[3]),"executed");
  };
  slotFinalizer(serialLoop);
  const parallel = decl(loop,"executeToolCallsParallel"), build = loops(parallel,"toolCalls");
  const immediate = only(build, n => ts.isIfStatement(n) && source(n.expression) === 'preparation.kind === "immediate"');
  assert.equal(source(call(immediate,"finalizedCalls.push").arguments[0]),"finalized");
  assert.ok(ts.isContinueStatement(immediate.thenStatement.statements.at(-1)));
  assert.ok(inlineCall(decl(immediate,"finalized").initializer.expression));
  slotFinalizer(build);
  const delayed = build.statement.statements.at(-1).expression;
  assert.equal(source(delayed.expression),"finalizedCalls.push");
  const job = delayed.arguments[0];
  assert.ok(ts.isArrowFunction(job));
  const late=job.body.statements[0];
  assert.equal(source(late.expression),"signal?.aborted");
  assert.ok(inlineCall(decl(late,"finalized").initializer.expression));
  assert.equal(source(job.body.statements.at(-1)),"return finalized;");
  const ordered = decl(parallel,"orderedFinalizedCalls").initializer;
  assert.ok(ts.isAwaitExpression(ordered));
  assert.equal(source(ordered.expression.expression),"Promise.all");
  assert.equal(source(ordered.expression.arguments[0]),'finalizedCalls.map((entry) => (typeof entry === "function" ? entry() : Promise.resolve(entry)))');
  const publish = loops(parallel,"orderedFinalizedCalls");
  assert.ok(build.end < ordered.pos && ordered.end < publish.pos);
  checkPublication(publish);
  const finalize = decl(loop,"finalizeExecutedToolCall").body.statements.at(-1).expression;
  assert.equal(source(field(finalize,"toolCall")),"prepared.toolCall");
  const notify = decl(loop,"emitToolResultMessage").body.statements;
  assert.deepEqual(notify.map(s=>[source(s.expression.expression.arguments[0].properties[0].initializer),
    source(s.expression.expression.arguments[0].properties[1].initializer)]),
    [['"message_start"','toolResultMessage'],['"message_end"','toolResultMessage']]);
  assert.ok(notify.every(s=>ts.isAwaitExpression(s.expression)));

  const record = decl(loop,"createToolResultMessage").body.statements[0].expression;
  const project = new Map([["finalized.toolCall.id","toJson id"],["finalized.toolCall.name","toJson name"],
    ["finalized.isError","toJson failed"]]);
  assert.equal(source(field(record,"details")),"finalized.result.details");
  const fields = ["toolCallId","toolName","isError"].map(key => {
    const from=source(field(record,key));
    assert.ok(project.has(from),from);
    return '('+JSON.stringify(key)+','+project.get(from)+')';
  });
  writeData('import Lean.Data.Json\nnamespace HarnessSecurity.PiBatchData\nopen Lean\n'+
    'def fields (id name : String) (details : Option Json) (failed : Bool) : Json := Json.mkObj (['+fields.join(',')+'] ++ (details.map (fun d => ("details",d))).toList)\nend HarnessSecurity.PiBatchData\n');
};
