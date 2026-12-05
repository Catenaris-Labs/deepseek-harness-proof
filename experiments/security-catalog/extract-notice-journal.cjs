// The lane and wake flag come from the three actual Agent methods. The send
// expression itself is shared with the existing PromptCheckpoint projection.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
function pinned(file) {
  const p="packages/"+file, b=fs.readFileSync(path.join(dsh,p));
  assert.equal(createHash("sha256").update(b).digest("hex"),require("./sources.json")["dsh:"+p]);
  return parse(b.toString());
}
const agent=pinned("core/agent-loop/src/agent.ts"), manager=pinned("subagent/subagent/src/manager.ts");
const message=pinned("subagent/subagent/src/continuation-messages.ts");
const compact=n=>n.getText().replace(/\s/gu,"");
const call=(node,name)=>only(node,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
const inject=decl(manager,"notifySettlement");
assert.equal(compact(call(inject,"parent.inject")),"parent.inject(message)");
const waking=decl(manager,"sendWaking"), deliver=decl(manager,"deliver");
assert.equal(compact(call(waking,"this.deliver")),"this.deliver(parentActivation,message,delivery)");
const live=waking.body.statements[1];
assert.equal(compact(live.expression),"parentActivation!==undefined&&activationAgent(parentActivation)===parent");
assert.equal(compact(deliver.body.statements[0].expression),"activation.closing!==undefined");
assert.equal(compact(deliver.body.statements[2].expression),"local.structured?.acceptsInput()===false");
const actions=["steer","followup","inject"].map(name=>call(decl(agent,name),"this.send").arguments);
const api=["steer","followup"];
for(const name of api){
  assert.equal(compact(call(waking,"parent."+name)),"parent."+name+"(message)");
  assert.equal(compact(call(deliver,"local.handle.agent."+name)),"local.handle.agent."+name+"(message)");
}
assert.ok(actions.every(args=>args.length===3 && args[0].getText()==="input"));
const select=index=>'mode === "inject" ? '+actions[2][index].getText()+' : mode === "steer" ? '+
  actions[0][index].getText()+" : "+actions[1][index].getText();
const user=call(decl(message,"createSettlementMessage"),"createUserMessage").arguments[0];
const src=user.properties.find(p=>p.name?.getText()==="source").initializer;
const prop=name=>src.properties.find(p=>p.name.getText()===name).initializer;
assert.equal(compact(prop("senderSessionId")),"childId");
assert.equal(compact(prop("stopReason")),"terminal.stopReason");
const tpl=only(user,n=>ts.isTemplateExpression(n)&&n.templateSpans.some(t=>t.expression.getText()==="JSON.stringify(terminal.structured)"));
const structured=only(user,n=>ts.isConditionalExpression(n)&&compact(n.condition)==="terminal.structured!==undefined");
assert.ok(structured.whenTrue.pos <= tpl.pos && tpl.end <= structured.whenTrue.end);
assert.equal(compact(structured.whenFalse),"[]");
assert.equal(tpl.templateSpans.length,1);
const text=JSON.stringify(tpl.head.text)+" + json + "+JSON.stringify(tpl.templateSpans[0].literal.text);
const storage=pinned("session/session-persistence-jsonl/src/storage.ts");
const enqueue=decl(storage,"enqueueLive");
assert.equal(compact(enqueue.body.statements[0]),"this.buffered.push(structuredClone(event))");
const installed=decl(storage,"install");
const listener=only(installed,n=>ts.isCallExpression(n) && n.arguments[0]?.getText()==="'session/event'");
assert.equal(compact(call(listener,"writers.get(session.id)?.enqueueLive").arguments[0]),"event");
const backend=pinned("session/session-persistence-jsonl/src/index.ts");
const identity=decl(backend,"assertStoredIdentity");
const guards=identity.body.statements.filter(ts.isIfStatement).map(n=>n.expression);
assert.deepEqual(guards.map(compact),["expectedId!==undefined&&meta.id!==expectedId","path!==expectedPath&&!awaitthis.sameFile(path,expectedPath,signal)"]);
const resolved=only(decl(backend,"sameFile"),n=>ts.isReturnStatement(n)&&compact(n.expression)==="actual===expected").expression;
const decode=decl(backend,"decodeStoredLog");
const identityCall=call(decode,"this.assertStoredIdentity"), checkId=call(decode,"assertStoredId");
assert.deepEqual(identityCall.arguments.map(compact),["path","SESSION_FORMAT_VERSION","parsed.meta","expectedId","signal"]);
assert.deepEqual(checkId.arguments.map(compact),["expectedId","parsed.meta"]);
assert.ok(identityCall.pos < checkId.pos && checkId.pos < call(decode,"this.memoizeStoredLog").pos);
const pathCall=call(identity,"generationLogPath");
assert.deepEqual(pathCall.arguments.map(compact),["this.root","meta.cwd","meta.id","storedVersion","this.compression"]);
fs.writeFileSync(path.join(out,"NoticeJournalProgram.ts"),[
  "function njWrongId(header: string, wanted: string): boolean { return header "+guards[0].right.operatorToken.getText()+" wanted; }",
  "function njOtherPath(path: string, canonical: string): boolean { return path "+guards[1].left.operatorToken.getText()+" canonical; }",
  "function njSameResolved(actual: string, expected: string): boolean { return "+resolved.getText()+"; }",
  "function njLane(mode: string): string { return "+select(1)+"; }",
  "function njWakes(mode: string): boolean { return "+select(2)+"; }",
  "function njKind(): string { return "+prop("kind").expression.getText()+"; }",
  "function njForm(): string { return "+prop("form").expression.getText()+"; }",
  "function njValue(json: string): string { return "+text+"; }"
].join("\n")+"\n");
