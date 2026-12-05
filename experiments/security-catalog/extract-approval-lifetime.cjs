const assert = require("node:assert/strict");
module.exports = function extract({ts,gateway,decl,only,call,lower,write}) {
  const code = [];
  const start = decl(gateway,"startRemoteEvent");
  const currentClients=only(start,n=>ts.isForOfStatement(n)&&n.expression.getText()==="this.remoteEventClients.values()");
  assert.equal(currentClients.statement.statements.length,1);
  const send=currentClients.statement.statements[0];
  assert.ok(ts.isIfStatement(send)&&!send.elseStatement);
  assert.equal(send.expression.getText(),"client.answers");
  assert.equal(send.thenStatement.getText(),"this.deliverRemoteEvent(pending, client)");
  const open=decl(gateway,"openRemoteEvents");
  const replay=only(open,n=>ts.isIfStatement(n)&&n.expression.getText()==="client.answers");
  const pendingLoop=only(replay,ts.isForOfStatement);
  assert.equal(pendingLoop.expression.getText(),"this.pendingRemoteEvents.values()");
  assert.equal(pendingLoop.statement.getText(),"this.deliverRemoteEvent(pending, client)");
  const close=only(open,n=>ts.isTryStatement(n)&&n.finallyBlock!==undefined);
  assert.equal(close.finallyBlock.statements.length,1);
  assert.equal(close.finallyBlock.statements[0].getText(),"this.removeRemoteEventClient(client)");
  const cleanup=decl(gateway,"removeRemoteEventClient");
  assert.deepEqual(cleanup.body.statements.map(n=>n.getText()),[
    "this.remoteEventClients.delete(client.id)",
    "for (const pending of [...client.deliveries.values()]) this.removeRemoteEventDelivery(pending, client)",
    "client.queue.end()"
  ]);
  const rpc=decl(gateway,"dispatchRpc");
  const client=decl(rpc,"client").initializer;
  assert.equal(client.getText(),"this.remoteEventClients.get(result.clientId)");
  assert.equal(only(rpc,n=>ts.isIfStatement(n)&&n.expression.getText()==="client.peer !== peer").thenStatement.statements[0].kind,
    ts.SyntaxKind.ThrowStatement);
  const occupied = only(start,ts.isWhileStatement).expression;
  code.push("function lifetimeOccupied(present: boolean): boolean { return "+
    lower(occupied,{"this.pendingRemoteEvents.has(id)":"present"})+"; }");
  const cancel = decl(gateway,"cancelRemoteEvent");
  const rejectOld = only(cancel,ts.isIfStatement);
  assert.ok(ts.isReturnStatement(rejectOld.thenStatement));
  code.push("function lifetimeIgnoreCancel(active: number, captured: number): boolean { return "+
    lower(rejectOld.expression,{"this.pendingRemoteEvents.get(pending.id)":"active","pending":"captured"})+"; }");
  function order(method,names) {
    const points=names.map(name=>call(decl(gateway,method),name).pos);
    assert.deepEqual(points,[...points].sort((a,b)=>a-b),method);
  }
  order("startRemoteEvent",["this.pendingRemoteEvents.set","signal.addEventListener","this.deliverRemoteEvent"]);
  order("deliverRemoteEvent",["pending.deliveries.add","client.deliveries.set","client.queue.push"]);
  order("removeRemoteEventClient",["this.remoteEventClients.delete","this.removeRemoteEventDelivery","client.queue.end"]);
  order("removeRemoteEventDelivery",["pending.deliveries.delete","client.deliveries.delete"]);
  order("settleRemoteEvent",["this.finishRemoteEvent","pending.source.resolve"]);
  order("cancelRemoteEvent",["this.finishRemoteEvent","pending.source.reject"]);
  order("finishRemoteEvent",["this.pendingRemoteEvents.delete","pending.releaseSignal","pending.releaseContext","this.removeRemoteEventDelivery"]);
  assert.equal(call(decl(gateway,"receiveRemoteEventResult"),"this.pendingRemoteEvents.get").arguments[0].getText(),"result.eventId");
  assert.equal(call(decl(gateway,"removeRemoteEventDelivery"),"pending.deliveries.delete").arguments[0].getText(),"client");
  write(code.join("\n")+"\n");
};
