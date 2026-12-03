// Audit data and recovery-control branches of the pinned approval implementation.
const assert = require("node:assert/strict");

module.exports = function extract({ts,dsh,decl,only,call,write}) {
  const service = dsh("interaction/user-approval/src/index.ts");
  const request = decl(service,"request");
  const s = request.body.statements;
  assert.equal(s.length,7);
  assert.equal(s[0].declarationList.declarations[0].initializer.getText(),"req.agent.session");
  assert.equal(s[1].expression.getText(),"!this.approvalStateOf(session).turnOpen");
  assert.equal(s[2].declarationList.declarations[0].initializer.getText(),"brandString<ApprovalRequestId>(randomUUID())");
  assert.equal(s[4].declarationList.declarations[0].initializer.getText(),"await this.decide(req, session)");
  assert.equal(s[6].expression.getText(),"outcome");
  const [ask,decide] = [s[3],s[5]].map(n => n.expression);
  for (const op of [ask,decide]) assert.equal(op.expression.getText(),"session.append");
  const fields = ask.arguments[1].properties;
  assert.deepEqual(fields.map(p=>p.getText()),["id","toolName: req.toolName",
    "...req.callId !== undefined ? { callId: req.callId } : {}","...req.reason !== undefined ? { reason: req.reason } : {}"]);
  assert.deepEqual(decide.arguments[1].properties.map(p=>p.getText()),["id","outcome"]);
  const pipeline = dsh("core/tools/src/pipeline.ts");
  const forwarded = call(decl(pipeline,"serviceAsk"),"approval.request").arguments[0].properties;
  assert.deepEqual(forwarded.map(p=>p.getText()),["agent: exec.agent","toolName: exec.name","callId: exec.callId",
    "...ask.reason !== undefined ? { reason: ask.reason } : {}",
    "...ask.displayReason !== undefined ? { displayReason: ask.displayReason } : {}","signal: exec.signal"]);
  const prep = decl(pipeline,"prepare").body.statements.find(ts.isTryStatement);
  assert.equal(prep.catchClause.block.statements[0].expression.properties[0].initializer.text,"final-result");
  const repair = decl(dsh("core/session/src/repair.ts"),"openTurnClosers");
  const switchNode = only(repair,ts.isSwitchStatement);
  const branches = switchNode.caseBlock.clauses.filter(ts.isCaseClause);
  const tag = action => {
    const clause = branches.find(c=>c.statements.some(n=>n.getText().includes(action)));
    assert.ok(clause,action);
    return clause.expression.text;
  };
  for(const name of ["turn/start","turn/end"]) {
    assert.equal(branches.find(c=>c.expression.text===name).statements[0].getText(),"pendingApprovals.clear()");
  }
  const askedTag=tag("if (openTurn !== null) pendingApprovals.add(event.data.id)");
  const decidedTag=tag("pendingApprovals.delete(event.data.id)");
  assert.equal(askedTag,ask.arguments[0].text);
  assert.equal(decidedTag,decide.arguments[0].text);
  const interrupted = only(repair,n=>ts.isIfStatement(n)&&n.expression.getText()==="cause.kind === 'interrupted'");
  const cancellation = interrupted.thenStatement.statements[0];
  assert.equal(cancellation.expression.getText(),"pendingApprovals");
  const row = call(cancellation,"closers.push").arguments[0];
  assert.deepEqual(row.properties.map(p=>p.getText()),["type: 'approval/decided'","seq: SessionSeq(seq++)","time","data: { id, outcome: 'cancelled' }"]);
  const tags = {"Start":"turn/start","End":"turn/end","Asked":askedTag,"Decided":decidedTag};
  const functions = Object.entries(tags).map(([name,t])=>
    "function audit"+name+"(tag: string): boolean { return tag === "+JSON.stringify(t)+"; }");
  for(const [name,value] of [["AskTag",askedTag],["DecisionTag",decidedTag],["Cancelled",row.properties[3].initializer.properties[1].initializer.text]])
    functions.push("function audit"+name+"(): string { return "+JSON.stringify(value)+"; }");
  write(functions.join("\n")+"\n");
};
