const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,only,decl,read,loaded} = require("./approval-display-source.cjs")(compiler,dsh);
const builder = read("client/ui-trajectory/src/client/trajectory-snapshot-builder.ts");
const assembler = read("client/ui-conversation/src/client/conversation/assembler.ts");
const {tool,layout} = loaded;
const idx = decl(layout,"indexResults");
const put = only(idx,n => ts.isCallExpression(n) && n.expression.getText() === "map.set");
assert.deepEqual(put.arguments.map(a=>a.getText()),["node.callId","node"]);
const cond = only(idx,ts.isIfStatement).expression;
assert.equal(decl(decl(layout,"expandAssistant"),"result").initializer.getText(),"results.get(block.callId)");
const commit = decl(loaded.batch,"commit").getText();
assert.ok(commit.includes("sourceEventSeqs: [callSeq!]"));
assert.ok(decl(builder,"snapshot").getText().includes("finalized.sort((left, right) => left.seq - right.seq)"));
assert.ok(decl(assembler,"acceptMatch").getText().includes("match.role === 'start' && context.start === undefined"));
const root = decl(tool,"rootResult");
const field = (node,name) => only(node,n => ts.isPropertyAssignment(n) && n.name.getText() === name).initializer.getText();
assert.equal(field(root,"seq"),"match.event.seq");
assert.equal(field(root,"callId"),"String(message.source.callId)");
assert.equal(field(decl(tool,"projectCall"),"seq"),"interruptedAt.seq - 0.8");
assert.equal(field(decl(layout,"expandAssistant"),"resultSeq"),"result.seq");
assert.ok(decl(layout,"expandAssistant").getText().includes("isError: result.isError"));
assert.ok(decl(tool,"fallbackState").getText().includes("context.matches.find(match => match.event.type === 'tool/result')"));
const accepts = decl(assembler,"matchKey").getText();
assert.ok(accepts.includes("conversationContextKey(definition.kind, id)"));
assert.ok(!decl(tool,"trajectoryToolDefinition").initializer.properties.some(p=>p.name?.text==="scopeByStep"));
assert.equal(field(root,"content"),"message.content");
assert.equal(field(root,"isError"),"message.isError === true");
const close = decl(tool,"interruption").body.statements.filter(ts.isIfStatement);
assert.deepEqual(close.map(s=>s.thenStatement.expression.getText()),["location.step.end","location.turn.end"]);
const rules = close.map(s=>s.expression.getText().replaceAll("location?.kind","kind")
  .replaceAll("location.step.status","stepStatus").replaceAll("location.turn.status","turnStatus"));
fs.writeFileSync(path.join(out,"TrajectoryOriginProgram.ts"),[
  "function trResultKind(kind: string): boolean { return "+cond.getText().replace("node.kind","kind")+"; }",
  "function trBoundary(kind: string, stepStatus: string, turnStatus: string): string { "+
    "if ("+rules[0]+") return 'step'; if ("+rules[1]+") return 'turn'; return ''; }",
  // A JS Map with string keys uses exact string equality. Keys selected above.
  "function trIdMatch(key: string, lookup: string): boolean { return key === lookup; }"
].join("\n")+"\n");
