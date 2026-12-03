const assert = require("node:assert/strict");
module.exports = function extract({ts,gateway,decl,only,call,lower,write}) {
  const code = [];
  const start = decl(gateway,"startRemoteEvent");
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
