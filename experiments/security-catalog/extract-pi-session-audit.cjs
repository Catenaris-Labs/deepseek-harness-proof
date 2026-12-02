// Pin the event-to-entry boundary, then translate SessionManager._persist to
// its ordered Node filesystem requests. Effects are interpreted in Lean.
const assert = require("node:assert/strict");
module.exports = function extract({ts, agent, loop, core, cli, sessions, decl, only, call, writeProgram, writePlan}) {
  const launch = decl(cli,"createSessionManager").body.statements;
  assert.equal(launch.at(-1).getText(),"return SessionManager.create(cwd, sessionDir, { id: parsed.sessionId });");
  assert.equal(decl(sessions,"create").body.statements[0].getText(),"return new SessionManager(cwd, sessionDir, undefined, true, options);");
  const fresh = decl(sessions,"newSession").body;
  assert.ok(fresh.statements.some(n=>n.getText()==="this.fileEntries = [header];"));
  assert.ok(fresh.statements.some(n=>n.getText()==="this.flushed = false;"));
  const handle = only(agent, n => ts.isPropertyDeclaration(n) && n.name.getText() === "_handleAgentEvent").initializer;
  const directCalls = [];
  function visit(n) {
    if (ts.isCallExpression(n) && n.expression.getText().startsWith("this.sessionManager.")) directCalls.push(n);
    ts.forEachChild(n, visit);
  }
  visit(handle);
  assert.deepEqual(directCalls.map(n => n.expression.getText()),
    ["this.sessionManager.appendCustomMessageEntry", "this.sessionManager.appendMessage"]);
  const [custom, regular] = directCalls;
  const guarding = n => { while (n && !ts.isIfStatement(n)) n = n.parent; assert.ok(n); return n; };
  const roleGuard = guarding(regular), customGuard = guarding(custom), messageEnd = guarding(customGuard.parent);
  assert.equal(customGuard.elseStatement, roleGuard);
  assert.equal(messageEnd.parent, handle.body);
  assert.equal(regular.arguments[0].getText(), "event.message");
  assert.deepEqual(custom.arguments.map(n => n.getText()), ["customType","content","display","details"].map(k => "event.message."+k));
  const sub = only(agent, n => ts.isCallExpression(n) && n.getText() === "this.agent.subscribe(this._handleAgentEvent)");
  assert.ok(sub);
  const notify = call(handle,"this._emitExtensionEvent");
  assert.ok(ts.isAwaitExpression(notify.parent));
  assert.ok(handle.body.statements.indexOf(notify.parent.parent) < handle.body.statements.indexOf(messageEnd));
  assert.ok(decl(core,"processEvents").getText().includes("await listener(event, signal);"));
  const addition = decl(sessions,"_appendEntry");
  assert.deepEqual(addition.body.statements.slice(1,4).map(n=>n.getText()),
    ["this.fileEntries.push(entry);","this.byId.set(entry.id, entry);","this.leafId = entry.id;"]);
  assert.equal(addition.body.statements[4].tryBlock.statements[0].getText(),"this._persist(entry);");
  for (const [method,tag] of [["appendMessage","message"],["appendCustomMessageEntry","custom_message"]]) {
    const body = decl(sessions,method);
    const obj = decl(body,"entry").initializer;
    assert.equal(obj.properties.find(p=>p.name.text==="type").initializer.text,tag);
    assert.equal(call(body,"this._appendEntry").arguments[0].getText(),"entry");
  }
  const writer = decl(sessions,"_persist");
  const [disabled, branch] = writer.body.statements;
  assert.equal(writer.body.statements.length,2);
  const [noChat,...create] = branch.thenStatement.statements;
  for (const cond of [disabled,noChat]) assert.ok(ts.isReturnStatement(cond.thenStatement));
  assert.equal(branch.expression.getText(),"!this.flushed");
  assert.equal(noChat.expression.getText(),"!this._hasConversation()");
  const hasChat = call(decl(sessions,"_hasConversation"),"this.fileEntries.some").arguments[0].body;
  const functions = [];
  function guard(name, params, node, fields) {
    let expr = node.getText().replace(/\s+/g," ");
    for (const [path,key] of Object.entries(fields)) expr = expr.replaceAll(path,key);
    functions.push("function "+name+"("+params+"): boolean { return "+expr+"; }");
  }
  guard("sessionEndEvent","kind: string",messageEnd.expression,{"event.type":"kind"});
  guard("sessionCustomRole","role: string",customGuard.expression,{"event.message.role":"role"});
  guard("sessionMessageRole","role: string",roleGuard.expression,{"event.message.role":"role"});
  guard("sessionConversation","tag: string, role: string",hasChat,{"e.type":"tag","e.message.role":"role"});
  guard("sessionSkipFile","enabled: boolean, pathPresent: boolean",disabled.expression,{"this.persist":"enabled","this.sessionFile":"pathPresent"});
  const process = decl(core,"processEvents");
  const sw = only(process,ts.isSwitchStatement);
  assert.equal(sw.expression.getText(),"event.type");
  const pendingCases = sw.caseBlock.clauses.filter(n=>n.getText().includes("this._state.pendingToolCalls"));
  const rules = pendingCases.map(c=>{
    const [copy,update,assign,done] = c.statements[0].statements;
    assert.equal(copy.getText(),"const pendingToolCalls = new Set(this._state.pendingToolCalls);");
    assert.deepEqual(update.expression.arguments.map(n=>n.getText()),["event.toolCallId"]);
    assert.equal(assign.getText(),"this._state.pendingToolCalls = pendingToolCalls;");
    assert.ok(ts.isBreakStatement(done));
    const pred = { "pendingToolCalls.add":"sameId || wasPending", "pendingToolCalls.delete":"!sameId && wasPending" }[update.expression.expression.getText()];
    assert.ok(pred);
    return "if (kind === "+c.expression.getText()+") return "+pred+";";
  });
  assert.equal(rules.length,2);
  functions.push("function sessionPending(kind: string, sameId: boolean, wasPending: boolean): boolean { "+
    rules.join(" ")+" return wasPending; }");
  const stream = decl(loop,"streamAssistantResponse");
  const endings = [];
  function returns(n) {
    if (ts.isFunctionLike(n) && n!==stream) return;
    if (ts.isReturnStatement(n)) {
      assert.equal(n.expression.getText(),"finalMessage");
      const statements = n.parent.statements;
      const awaited = statements[statements.indexOf(n)-1].expression;
      assert.ok(ts.isAwaitExpression(awaited));
      assert.equal(awaited.expression.expression.getText(),"emit");
      const props = awaited.expression.arguments[0].properties;
      assert.equal(props.length,2);
      assert.equal(props[1].initializer.getText(),"finalMessage");
      endings.push(props[0].initializer.text);
    }
    ts.forEachChild(n,returns);
  }
  returns(stream);
  assert.deepEqual(endings,["message_end","message_end"]);
  functions.push("function sessionFinalEvent(iterableEnded: boolean): string { return iterableEnded ? "+
    JSON.stringify(endings[1])+" : "+JSON.stringify(endings[0])+"; }");
  const turn = decl(loop,"runLoop"), response = call(turn,"streamAssistantResponse");
  assert.ok(ts.isAwaitExpression(response.parent));
  assert.equal(response.parent.parent.name.getText(),"message");
  const group = response.parent.parent.parent.parent.parent.statements;
  const rejected = group.find(n=>ts.isIfStatement(n)&&n.expression.getText().includes("message.stopReason"));
  assert.ok(ts.isReturnStatement(rejected.thenStatement.statements.at(-1)));
  const batch = call(turn,"executeToolCalls");
  assert.deepEqual(batch.arguments.slice(0,3).map(n=>n.getText()),["currentContext","message","config"]);
  const ternary = batch.parent.parent;
  assert.equal(ternary.whenFalse,batch.parent);
  assert.equal(ternary.whenTrue.expression.expression.getText(),"failToolCallsFromTruncatedMessage");
  const dispatch = guarding(batch);
  assert.ok(group.indexOf(response.parent.parent.parent.parent) < group.indexOf(rejected) && group.indexOf(rejected) < group.indexOf(dispatch));
  assert.equal(decl(turn,"toolCalls").initializer.getText(),'message.content.filter((c) => c.type === "toolCall")');
  functions.push("function sessionBatch(stop: string, hasCalls: boolean): boolean { return !("+
    rejected.expression.getText().replaceAll("message.stopReason","stop")+") && ("+
    dispatch.expression.getText().replace("toolCalls.length > 0","hasCalls")+") && !("+
    ternary.condition.getText().replace("message.stopReason","stop")+"); }");
  const filter = decl(turn,"toolCalls").initializer.arguments[0].body;
  guard("sessionCallBlock","tag: string",filter,{"c.type":"tag"});
  const entryObj = decl(decl(sessions,"appendMessage"),"entry").initializer;
  const fields = entryObj.properties.map(p=>{
    const source = ts.isShorthandPropertyAssignment(p) ? p.name.getText() : p.initializer.getText();
    if (p.initializer && ts.isStringLiteral(p.initializer)) return "("+JSON.stringify(p.name.text)+",(Lean.toJson "+JSON.stringify(p.initializer.text)+"))";
    const values = {"generateId(this.byId)":"(Lean.toJson id)",
      "this.leafId":"(Lean.toJson parent)","new Date().toISOString()":"(Lean.toJson stamp)",message:"message"};
    assert.ok(Object.hasOwn(values,source),source);
    return "("+JSON.stringify(p.name.text)+","+values[source]+")";
  });
  writeProgram(functions.join("\n")+"\n");
  // Decode every successful-path statement. try/finally is flattened only on return without exception.
  function action(n) {
    if (ts.isTryStatement(n)) {
      assert.equal(n.catchClause,undefined);
      return [...n.tryBlock.statements,...n.finallyBlock.statements].flatMap(action);
    }
    if (ts.isForOfStatement(n)) {
      assert.equal(n.initializer.getText(),"const e");
      assert.equal(n.expression.getText(),"this.fileEntries");
      assert.deepEqual(n.statement.statements.map(s=>s.getText()),['writeFileSync(fd, `${JSON.stringify(e)}\\n`);']);
      return ["writeAll"];
    }
    const ops = new Map([
      ['mkdirSync(dirname(this.sessionFile), { recursive: true });',"mkdir"],
      ['const fd = openSync(this.sessionFile, "wx");',"openNew"],
      ["closeSync(fd);","close"],["this.flushed = true;","flushed"],
      ['appendFileSync(this.sessionFile, `${JSON.stringify(entry)}\\n`);',"append"],
    ]);
    assert.ok(ops.has(n.getText()),n.getText());
    return [ops.get(n.getText())];
  }
  const ops = ns => "["+ns.flatMap(action).map(op=>"."+op).join(", ")+"]";
  writePlan(["import Lean.Data.Json", "namespace HarnessSecurity.PiFilePlan",
    "def messageEntry (id : String) (parent : Option String) (stamp : String) (message : Lean.Json) : Lean.Json := Lean.Json.mkObj ["+fields.join(",")+"]","inductive Op | mkdir | openNew | writeAll | close | flushed | append deriving DecidableEq, Repr",
    "def first : List Op := "+ops(create),"def later : List Op := "+ops([...branch.elseStatement.statements]),"end HarnessSecurity.PiFilePlan"].join("\n")+"\n");
};
