// Lower the event gate and queue control predicates. Effectful resource and
// policy calls remain observations of the source at their actual call sites.
const assert=require("node:assert/strict");
module.exports=function extract({ts,dsh,decl,only,call,field,write}){
  const tree=dsh("api/gateway/src/index.ts");
  const body=decl(tree,"broadcastRemoteEvent"), loop=only(body,ts.isForOfStatement);
  const wire=decl(body,"wire").initializer;
  assert.deepEqual(wire.properties.map(p=>p.name.getText()),["type","event","args"]);
  assert.equal(field(wire,"event").getText(),"frame.event");
  assert.equal(field(wire,"args").getText(),"frame.args");
  assert.equal(body.body.statements[0].expression.expression.getText(),"assertRemoteEventFrame");
  assert.equal(loop.expression.getText(),"this.remoteEventClients.values()");
  const [selection,delivery]=loop.statement.statements;
  assert.equal(delivery.expression.expression.getText(),"client.queue.push");
  assert.equal(delivery.expression.arguments[0].getText(),"wire");
  const [resolve,invalid,policy]=selection.thenStatement.statements;
  assert.equal(resolve.expression.getText(),"!resolved");
  assert.deepEqual(call(resolve,"eventResources").arguments.map(a=>a.getText()),["frame.resources","frame.args"]);
  assert.equal(resolve.thenStatement.statements[1].getText(),"resolved = true");
  const request=call(policy,"this.ctx.remoteAccess.decide").arguments[0];
  assert.equal(field(request,"principal").getText(),"client.principal");
  const action=field(request,"action");
  assert.equal(action.templateSpans[0].expression.getText(),"frame.event");
  assert.equal(action.templateSpans[0].literal.text,"");
  assert.deepEqual(request.properties.map(p=>p.name.getText()),["principal","action","resources"]);
  const open=decl(tree,"openRemoteEvents"), client=decl(open,"client").initializer;
  assert.equal(field(client,"principal").getText(),"peer.principal");
  assert.equal(field(client,"answers").getText(),"peer.principal.kind === 'owner'");
  assert.equal(call(open,"this.remoteEventClients.set").getText(),"this.remoteEventClients.set(clientId, client)");
  assert.equal(call(open,"AbortSignal.any").arguments[0].getText(),"[signal, registration.lifetime.signal, peer.signal]");
  const collision=only(open,ts.isWhileStatement);
  assert.equal(collision.expression.getText(),"this.remoteEventClients.has(clientId)");
  const sub=decl(tree,"openWireStream").body.statements[0].thenStatement.statements;
  assert.deepEqual(sub.map(s=>(s.expression?.expression??s.expression)?.getText()),
    ["releaseUplink","assertPeerLive","requireInteractions","this.openRemoteEvents"]);
  const queue=only(tree,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteEventQueue");
  const enqueue=decl(queue,"push");
  assert.equal(enqueue.body.statements[0].getText(),"if (this.closed) return");
  assert.deepEqual(call(enqueue,"this.frames.pushBack").arguments.map(a=>a.getText()),["frame"]);
  const deque=dsh("util/deque/src/index.ts");
  assert.ok(decl(deque,"popFront").getText().includes("this.buffer[this.head]"));
  assert.ok(decl(deque,"pushBack").getText().includes("this.buffer[tail < this.buffer.length ? tail : tail - this.buffer.length] = value"));
  assert.equal(collision.statement.expression.right.expression.getText(),"randomUUID()");
  const reads=decl(queue,"iterate"), inner=only(reads,n=>ts.isWhileStatement(n)&&ts.isBinaryExpression(n.expression));
  assert.equal(inner.statement.expression.expression.getText(),"this.frames.popFront() as RemoteEventWireFrame");
  const stop=only(reads,n=>ts.isIfStatement(n)&&ts.isReturnStatement(n.thenStatement));
  const text=[
    'function feedType(): string { return '+JSON.stringify(field(wire,"type").text)+'; }',
    'function feedAction(name: string): string { return '+JSON.stringify(action.head.text)+' + name; }',
    'function feedAnswers(kind: string): boolean { return '+field(client,"answers").getText().replace("peer.principal.kind","kind")+'; }',
    'function feedSelect(answers: boolean, missing: boolean, decision: string): boolean {',
    '  if ('+selection.expression.getText().replace("client.answers","answers")+') {'];
  assert.equal(invalid.expression.getText(),"resources === undefined");
  assert.equal(policy.expression.right.text,"deny");
  for(const [node,cond] of [[invalid,"missing"],[policy,"decision === "+JSON.stringify(policy.expression.right.text)]]){
    assert.ok(ts.isContinueStatement(node.thenStatement));text.push("    if ("+cond+") return false;");
  }
  text.push("  }","  return true;","}",
    "function feedYield(size: number, aborted: boolean): boolean { return "+inner.expression.getText().replace("this.frames.size","size").replace("signal.aborted","aborted")+"; }",
    "function feedStop(closed: boolean, aborted: boolean): boolean { return "+stop.expression.getText().replace("this.closed","closed").replace("signal.aborted","aborted")+"; }");
  write(text.join("\n")+"\n");
};
