const assert = require("node:assert/strict");

module.exports = function ({ts, dsh, only, call, lower, write}) {
  const controller = dsh("api/session-controller/src/commands.ts");
  const session = dsh("core/session/src/index.ts");
  const method = (tree, name) => only(tree, node =>
    ts.isMethodDeclaration(node) && node.name.getText() === name);
  const compact = node => node.getText().replace(/\s+/g, "");
  const lookup = method(controller, "hasPromptRequest");
  const [read, init, scan, result] = lookup.body.statements;
  assert.equal(compact(read), "letreceipts=this.promptReceipts.get(session)");
  assert.equal(compact(init), "if(receipts===undefined){receipts={offset:SessionLogOffset(0),messages:newSet(),requests:newSet()}this.promptReceipts.set(session,receipts)}");
  assert.equal(compact(scan.expression), "receipts.offset!==session.seq");
  const [events, advance] = scan.thenStatement.statements;
  assert.equal(compact(events.expression), "session.snapshotEvents(receipts.offset)");
  assert.equal(compact(advance), "receipts.offset=session.seq");
  assert.equal(compact(result), "returnreceipts.requests.has(requestId)");
  const [skip, batch, loop] = events.statement.statements;
  const select = batch.declarationList.declarations[0].initializer;
  assert.equal(compact(select.whenTrue), "event.data.inserted");
  assert.equal(compact(select.whenFalse), "[event.data]");
  const [already, remember, inherited, source, record] = loop.statement.statements;
  assert.equal(compact(already), "if(receipts.messages.has(message.id))continue");
  assert.equal(compact(remember), "receipts.messages.add(message.id)");
  assert.equal(compact(inherited.expression), "event.seq<session.inheritedEventCount");
  assert.equal(compact(source), "constsource=message.source");
  assert.equal(compact(record.thenStatement), "receipts.requests.add(source.rpcId)");
  for (const branch of [skip, inherited]) assert.equal(compact(branch.thenStatement), "continue");
  const snapshot = method(session, "snapshotEvents");
  assert.equal(compact(call(snapshot,"this.log.slice")), "this.log.slice(fromSeq,toSeqExclusive)");
  assert.equal(compact(snapshot.parameters[1].initializer), "this.seq");
  const sequence = only(session,n=>ts.isGetAccessorDeclaration(n) && n.name.getText()==="seq");
  assert.equal(compact(sequence.body), "{returnSessionLogOffset(this.log.length)}");
  const def = (name, params, expr) => "function "+name+"("+params+"): boolean { return "+expr+"; }";
  write([
    def("phSkip", "tag: string", lower(skip.expression, {"event.type":"tag"})),
    def("phBatch", "tag: string", lower(select.condition, {"event.type":"tag"})),
    def("phSource", "kind: string, hasId: boolean", lower(record.expression,
      {"source.kind":"kind", "'rpcId' in source":"hasId"}))
  ].join("\n")+"\n");
};
