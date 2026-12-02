// Project identity comparisons and status checks; object identity at each
// Map/WeakMap lookup is represented by an uninterpreted stable token in Lean.
const assert = require("node:assert/strict");
module.exports = function registry({ts, session, loop, only, decl, call, fn, lower}) {
  const cls = only(session,n=>ts.isClassDeclaration(n)&&n.name?.text==="SessionStore");
  const enter=decl(cls,"enter"), live=decl(cls,"liveEntryFor"), announce=decl(cls,"announce"), detach=decl(cls,"detachEntered");
  const guards=enter.body.statements.filter(ts.isIfStatement);
  assert.equal(decl(enter,"id").initializer.getText(),"session.id");
  assert.deepEqual(call(enter,"this.store.set").arguments.map(x=>x.getText()),["id","entry"]);
  assert.deepEqual(call(enter,"attachments.set").arguments.map(x=>x.getText()),["session","entry"]);
  assert.deepEqual(guards.map(n=>n.expression.getText()),["this.store.has(id)","attachments.get(session) != null"]);
  fn("registryOccupied","keyOccupied: boolean, alreadyAttached: boolean","boolean", "keyOccupied || alreadyAttached");
  const liveCond=only(live,ts.isIfStatement).expression;
  fn("registryReject","noEntry: boolean, sameEntry: boolean","boolean",lower(liveCond,{"entry == null":"noEntry","this.store.get(entry.id) !== entry":"!sameEntry"}));
  const phase=announce.body.statements.find(ts.isIfStatement).expression;
  fn("registryAnnounced","status: string","boolean",lower(phase,{"entry.announcement":"status"}));
  assert.equal(decl(announce,"entry").initializer.getText(),"this.liveEntryFor(session)");
  assert.equal(decl(announce,"callbackArgs").initializer.getText(),"[session]");
  assert.equal(call(announce,"collectSessionCallbacks").arguments[1].getText(),"[entry.carrier, 'session/created', session]");
  assert.equal(call(announce,"callback").arguments[0].getText(),"...callbackArgs");
  fn("registryStale","sameEntry: boolean","boolean",lower(only(detach, n=>ts.isIfStatement(n)&&n.expression.getText().includes("this.store.get")).expression,{"this.store.get(entry.id) !== entry":"!sameEntry"}));
  assert.deepEqual(call(detach,"this.store.delete").arguments.map(n=>n.getText()),["entry.id"]);
  const resume=decl(loop,"resumeWith"), init=decl(loop,"initializeAgent");
  assert.match(call(resume,"this.initializeAgent").arguments[1].getText(),/session: preparation\.session,/);
  const publish=call(init,"agent.runMaintenance").arguments[0];
  const flush=call(publish,"this.appendUnstoredSuffix"), insert=call(publish,"agent.ctx.sessions.enter"), notify=call(publish,"agent.ctx.sessions.announce");
  assert.equal(flush.arguments[1].getText(),"session");
  assert.equal(insert.arguments[0].getText(),"session");
  assert.equal(notify.arguments[0].getText(),"session");
  assert.ok(flush.end<=insert.getStart() && insert.end<=notify.getStart());
};
