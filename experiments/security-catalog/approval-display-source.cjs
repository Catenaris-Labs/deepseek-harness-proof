const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const pins = require("./sources.json");
const assert = require("node:assert/strict");

function sources(compiler,dsh) {
  const {ts,only,decl,fingerprint} = require("../lemmascript-catalog/source.cjs")(compiler);
  const pinned = name => {
    const contents = fs.readFileSync(path.join(dsh,"packages",name));
    assert.equal(createHash("sha256").update(contents).digest("hex"),pins["dsh:packages/"+name],name);
    return contents.toString("utf8");
  };
  const read = name => {
    const full = path.join(dsh,"packages",name);
    return ts.createSourceFile(full,pinned(name),ts.ScriptTarget.Latest,true,
      name.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS);
  };
  const chat = read("client/ui-chat/src/client/chat/ApprovalCommand.tsx");
  const panel = read("client/ui-approval/src/client/ApprovalPanel.tsx");
  const card = read("client/ui-approval/src/client/ApprovalCard.tsx");
  const pending = read("client/ui-approval/src/client/contract/slots.ts");
  const listener = read("client/ui-approval/src/client/index.ts");
  const table = read("client/ui-trajectory/src/client/TrajectoryTable.tsx");
  const layout = read("client/ui-trajectory/src/client/layout.ts");
  const record = read("client/ui-trajectory/src/client/trajectory-record.ts");
  const tool = read("client/ui-trajectory/src/client/trajectory-tool-definition.ts");
  const batch = read("core/tools/src/batch.ts");
  const when = only(decl(chat,"ApprovalCommand"),ts.isIfStatement).expression;
  const field = decl(decl(chat,"commandOf"),"command").initializer;
  const matches = when.getText().replace("root !== undefined","present")
    .replace("root.callId === callId","sameId").replace("!('kind' in root)","!settled")
    .replace("root.phase","phase");
  const program = [
    "function avMatch(present: boolean, sameId: boolean, settled: boolean, phase: string): boolean { return "+matches+"; }",
    "function avField(name: string): string { return "+field.condition.getText().replace("call.name","name")+
      ' ? "'+field.whenTrue.name.text+'" : "'+field.whenFalse.name.text+'"; }'
  ];
  const key=decl(record,"trajectoryRecordId");
  // Source template fragments have real NUL separators. Supply the numeric
  // suffixes as JS decimal text at the host boundary to avoid Number rounding.
  for(const [i,node] of key.body.statements.entries()) {
    if(i===0) continue;
    const expr=(node.thenStatement??node).expression;
    assert.equal(expr.head.text,"");
    const [kind,end]=expr.templateSpans;
    assert.equal(kind.expression.getText(),"cell.kind");
    assert.equal(end.literal.text,"");
    const tag = ["","Call","Seq","Index"][i];
    program.push("function av"+tag+"Key(kind: string, value: string): string { return kind + "+
      JSON.stringify(kind.literal.text)+" + value; }");
  }
  const running = only(layout, n => ts.isForOfStatement(n) && n.expression.getText() === "runningCalls" &&
    n.statement.getText().includes("seenCalls.has(call.callId)"));
  const skip = running.statement.statements[0];
  assert.ok(ts.isIfStatement(skip) && ts.isContinueStatement(skip.thenStatement));
  program.push("function avSkipRunning(phase: string, seen: boolean): boolean { return " +
    skip.expression.getText().replace("call.phase","phase").replace("seenCalls.has(call.callId)","seen") + "; }");
  const member = (node,name) => only(node, n => ts.isPropertyAssignment(n) && n.name.getText() === name);
  assert.equal(member(decl(running,"laidList"),"inputDetail").initializer.getText(),"call.argsRaw");
  assert.equal(member(decl(tool,"rootCall"),"argsRaw").initializer.getText(),"match.event.data.arguments");
  assert.equal(member(decl(batch,"start"),"arguments").initializer.getText(),"block.arguments");
  const agent = read("core/agent-loop/src/agent.ts");
  const projection = read("client/ui-trajectory/src/client/trajectory-event-projection.ts");
  const assistant = read("client/ui-trajectory/src/client/trajectory-assistant-definition.ts");
  const toolCalls = decl(agent,"toolCalls").initializer;
  assert.equal(toolCalls.expression.getText(),"message.content.filter");
  program.push("function avAgentTool(tag: string): boolean { return " +
    toolCalls.arguments[0].body.getText().replace("block.type","tag") + "; }");
  const admission = decl(agent,"invalidBatch");
  assert.equal(admission.initializer.getText(),"duplicateToolCallError(toolCalls)");
  const scope = admission.parent.parent.parent;
  const append = only(scope,n => ts.isCallExpression(n) && n.expression.getText() === "this.session.append" &&
    n.arguments[0]?.text === "assistant/message");
  assert.ok(append.arguments[1].properties.some(p => ts.isShorthandPropertyAssignment(p) && p.name.text === "message"));
  const limited = scope.statements.find(s => ts.isIfStatement(s) && s.expression.getText().includes("'max-tokens'"));
  assert.equal(limited.thenStatement.getText(),"return { kind: 'max-tokens' }");
  assert.ok(append.pos < limited.pos);
  program.push("function avAtTokenLimit(finish: string): boolean { return " +
    limited.expression.getText().replace("finish.kind","finish") + "; }");
  const execute = only(scope,n => ts.isCallExpression(n) && n.expression.getText() === "this.loopCtx.tools.execute");
  assert.equal(member(execute,"calls").initializer.getText(),"toolCalls");
  assert.ok(toolCalls.pos < admission.pos && admission.pos < append.pos && append.pos < execute.pos);
  const final = decl(assistant,"finalNode").body.statements.find(ts.isIfStatement);
  assert.equal(member(final.thenStatement,"blocks").initializer.getText(),"toAssistantBlocks(event.data.message.content)");
  const toBlock = decl(projection,"toAssistantBlock");
  const variant = only(toBlock,n => ts.isCaseClause(n) && n.expression.text === "tool-call");
  const fields = variant.statements[0].expression;
  assert.equal(member(fields,"argsRaw").initializer.getText(),"block.arguments");
  assert.equal(member(fields,"callId").initializer.getText(),"String(block.id)");
  const expand = decl(layout,"expandAssistant");
  assert.equal(member(expand,"inputDetail").initializer.getText(),"block.argsRaw");
  const skipOther = only(expand,n => ts.isIfStatement(n) && ts.isContinueStatement(n.thenStatement));
  program.push("function avAssistantSkip(kind: string): boolean { return " +
    skipOther.expression.getText().replace("block.kind","kind") + "; }");
  const nativeEdit = read("fs/tool-fs/src/edit.ts");
  const sandbox = read("fs/tool-fs/src/sandbox.ts");
  const params = member(decl(nativeEdit,"applyEditTool"),"parameters").initializer;
  assert.deepEqual(params.properties.filter(ts.isPropertyAssignment).map(p => p.name.text),
    ["file_path","old_string","new_string","replace_all"]);
  assert.deepEqual(decl(sandbox,"schemaFields").body.statements[0].expression.properties.map(p => p.name.text),
    ["sandbox_permissions","justification"]);
  const pipe = read("core/tools/src/pipeline.ts");
  assert.equal(decl(decl(pipe,"createExecution"),"detached").initializer.getText(),"snapshotJsonValue(exec.arguments)");
  assert.ok(decl(pipe,"createExecution").getText().includes("arguments: deepFreeze(detached)"));
  read("util/values/src/index.ts");
  const toolDir = "client/ui-tool/src/client/tool/";
  const row = read(toolDir + "components/ToolRow.tsx");
  const fileRow = read(toolDir + "toolviews/file-mutation-row.tsx");
  const callTree = read(toolDir + "ToolCallTree.tsx");
  const diff = read(toolDir + "models/diff-card-model.ts");
  const rawCall = read(toolDir + "models/raw-tool-call.ts");
  const model = read(toolDir + "models/tool-call-model.ts");
  const canExpand = decl(row, "expandable").initializer.getText()
    .replace("inputRaw !== null", "hasInput").replace("outputText !== null", "hasOutput")
    .replace("card !== null", "hasCard");
  program.push("function avCanExpand(state: string, hasInput: boolean, hasOutput: boolean, hasCard: boolean): boolean { return " + canExpand + "; }");
  const visible = decl(row, "open").initializer.getText();
  program.push("function avOpen(expanded: boolean, expandable: boolean): boolean { return " + visible + "; }");
  assert.equal(decl(row, "expandedContent").initializer.arguments[0].body.condition.getText(), "open");
  const button = only(row, n => ts.isJsxElement(n) && n.openingElement.tagName.getText() === "button" &&
    n.openingElement.attributes.properties.some(p => p.initializer?.getText() === "{inspect}"));
  assert.equal(button.parent.parent.left.getText(), "inspect !== undefined");
  const focus=only(table,n=>ts.isCallExpression(n)&&n.expression.getText()==="flattenRecords(turns).find");
  assert.equal(focus.arguments[0].body.getText(),"record.cell.callId === inspectCallId");
  const select=decl(table,"selectedTemplate").initializer.arguments[0];
  assert.match(select.getText(),/allRecords.find\(record => trajectoryRecordId\(record.cell\) === selectedRecordId\)/);
  assert.match(decl(table,"currentRecord").getText(),/streamingCellsByIndex.get\(record.cell.index\)/);
  const chatTool=read("client/ui-chat/src/client/conversation-nodes/tool.ts");
  const tree=read("client/ui-primitives/src/JsonTree.tsx");
  const mounts=pinned("bundle/web-app/cordis.patch.yml");
  for(const id of ["ui-conversation","ui-approval","ui-chat","ui-tool","ui-trajectory"]) {
    assert.ok(mounts.includes("- id: "+id+"\n      name: '@deepseek-ai/dsh-client-"+id+"'"));
  }
  const views=pinned("client/ui-conversation/src/client/apply.ts");
  assert.ok(views.includes("openView(target.target, target.toolCallFocus(callId))"));
  assert.ok(pinned("client/ui-trajectory/src/client/trajectory-snapshot-builder.ts").includes("toolCallFocus: callId => callId"));
  assert.ok(pinned("client/ui-chat/src/client/apply.ts").includes("ctx.slots.register({ name: 'conversation.approval.detail' }, ApprovalCommand)"));
  const timeline=pinned("client/ui-trajectory/src/client/TrajectoryView.tsx");
  assert.ok(timeline.includes("turns={timelineTurns}") && timeline.includes("streamingCells={streamingCells}"));
  assert.ok(decl(table,"openRecordSummary").getText().includes("setSelectedRecordId(trajectoryRecordId(target.cell))"));
  const start=decl(batch,"startCall").getText();
  assert.match(start,/settlement.start\(call.block\)[\s\S]*await pipeline.prepare\(call.exec\)/);
  const loaded = {assistant,projection,agent,row,fileRow,callTree,diff,rawCall,model,tree,chatTool,chat,panel,card,pending,listener,table,layout,record,tool,batch};
  return {ts,only,decl,fingerprint,read,program,loaded,focus,select};
}
module.exports=sources;
if(require.main===module){
  const [compiler,dsh,out]=process.argv.slice(2);
  const {program}=sources(compiler,dsh);
  fs.writeFileSync(path.join(out,"ApprovalDisplayProgram.ts"),program.join("\n")+"\n");
}
