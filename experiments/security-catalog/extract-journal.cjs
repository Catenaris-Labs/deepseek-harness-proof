// Tie numeric assignments to the Session implementation which actually pushes
// each tool/call, tool/result, batch member, or ignorable plugin record.
const assert = require("node:assert/strict");
module.exports = function journal({ts, session, batch, decl, only, call, fn, lower}) {
  const cls = only(session, n => ts.isClassDeclaration(n) && n.name?.text === "Session");
  const method = name => only(cls, n => ts.isMethodDeclaration(n) && n.name.getText() === name && !!n.body);
  const single = method("append"), many = method("#appendEvents"), record = method("#appendRecord");
  const create = decl(session,"createAppendEvent");
  assert.match(create.getText(), /deepFreeze\(\{ type, seq, time: Date.now\(\), data, \.\.\.surface \}/);
  assert.match(decl(session,"snapshotAppend").getText(), /return \{ type, data: dataSnapshot, surface \}/);
  assert.equal(call(single,"SessionSeq").arguments[0].getText(),"this.log.length");
  assert.equal(call(record,"SessionSeq").arguments[0].getText(),"this.log.length");
  assert.equal(decl(many,"startSeq").initializer.getText(),"this.log.length");
  assert.equal(call(single,"this.commit").arguments[0].getText(),"event");
  assert.equal(call(record,"this.commit").arguments[0].getText(),"record");
  assert.equal(call(method("commit"),"this.log.push").arguments[0].getText(),"event");
  assert.equal(call(many,"this.log.push").parent.parent.getText(),"for (const event of events) this.log.push(event)");
  const guard = only(cls.members.find(ts.isConstructorDeclaration), n=>ts.isIfStatement(n) && n.expression.getText()==="snapshot.seq !== index");
  assert.ok(ts.isThrowStatement(guard.thenStatement.statements[0]));
  const start = decl(batch,"start");
  assert.match(start.body.getText(),/return agent!\.session\.append\('tool\/call',[\s\S]+\)\.seq/);
  fn("journalRejectSeed","seq: number, index: number","boolean",lower(guard.expression,{"snapshot.seq":"seq"}));
  fn("journalBatchSeq","start: number, index: number","number",
    lower(call(many,"SessionSeq").arguments[0],{"startSeq":"start"}));
  fn("journalSingleSeq","length: number","number",lower(call(single,"SessionSeq").arguments[0],{"this.log.length":"length"}));
};
