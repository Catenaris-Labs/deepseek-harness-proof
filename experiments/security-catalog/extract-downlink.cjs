// Translate the pump's frame literals, including shorthand members, and
// check the ordering and receiver of the asynchronous socket write.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,call,field,write,writeProgram}) {
  const src = dsh("api/gateway/src/stream-server.ts");
  const connection = only(src,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteStreamMuxConnection");
  const pump = decl(connection,"pump");
  const loop = only(pump,n=>ts.isForOfStatement(n)&&n.awaitModifier);
  assert.equal(loop.expression.getText(),"source");
  assert.equal(loop.initializer.declarations[0].name.text,"value");
  assert.equal(loop.statement.statements[0].expression.getText(),"writeFailure !== undefined");
  assert.equal(call(decl(connection,"openStream"),"this.pump").arguments[0].getText(),"message.streamId");
  const terminal = only(pump,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.send"&&ts.isObjectLiteralExpression(n.arguments[0])&&field(n.arguments[0],"type").text==="end");
  const failure = call(decl(connection,"sendFailure"),"this.send");
  const definitions = ["import Lean.Data.Json","namespace HarnessSecurity.DownlinkWire","open Lean"];
  for(const [name,node,params] of [["item",call(loop,"this.send"),"(streamId : String) (value : Option Json)"],
    ["finish",terminal,"(streamId : String)"],["failure",failure,"(streamId : String) (reason : Json)"]]){
    const props = node.arguments[0].properties;
    const fields = props.map(p=>{
      const key=JSON.stringify(p.name.text),v=p.initializer??p.name;
      if(ts.isStringLiteral(v))return "[("+key+",toJson "+JSON.stringify(v.text)+")]";
      const term=v.getText();
      if(term==="streamId")return "[("+key+",toJson streamId)]";
      if(term==="value")return "(value.toList.map fun j => ("+key+",j))";
      assert.equal(term,"this.failure(error)");
      return "[("+key+",reason)]";
    });
    definitions.push("def "+name+" "+params+" : Json := Json.mkObj ("+fields.join(" ++ ")+")");
  }
  const send=decl(connection,"send");
  assert.equal(call(send,"JSON.stringify").arguments[0].getText(),"message");
  const chained=call(send,"this.writes.then"), deferred=chained.arguments[0].body;
  assert.equal(deferred.expression.getText(),"Promise");
  const body=deferred.arguments[0].body;
  assert.equal(body.statements[0].expression.getText(),"this.socket.readyState !== WebSocket.OPEN");
  assert.equal(body.statements[0].thenStatement.statements.at(-1).getText(),"return");
  const native=call(send,"this.socket.send");
  assert.equal(native.arguments[0].getText(),"text");
  assert.equal(call(send,"delivery.catch").parent.left.getText(),"this.writes");
  assert.equal(call(send,"delivery.catch").arguments[0].body.getText(),"undefined");
  assert.equal(only(connection,n=>ts.isPropertyDeclaration(n)&&n.name.text==="writes").initializer.getText(),"Promise.resolve()");
  assert.ok(call(send,"JSON.stringify").pos < chained.pos && chained.pos < native.pos);
  const ui=dsh("api/gateway/src/client/stream-client.ts");
  const client=only(ui,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteStreamMuxClient");
  const inbox=only(ui,n=>ts.isClassDeclaration(n)&&n.name.text==="StreamInbox");
  const receive=decl(client,"receive"), route=decl(receive,"stream").initializer;
  assert.equal(receive.body.statements[0].getText(),"if (socket !== this.socket) return");
  assert.equal(route.getText(),"this.streams.get(frame.streamId)");
  assert.deepEqual(call(receive,"stream.inbox.push").arguments.map(a=>a.getText()),["frame"]);
  assert.deepEqual(call(receive,"parseRemoteStreamServerMessage").arguments.map(a=>a.getText()),["data"]);
  assert.equal(call(decl(inbox,"push"),"this.frames.pushBack").arguments[0].getText(),"frame");
  assert.equal(decl(inbox,"push").body.statements[0].getText(),"if (this.failure !== undefined) return");
  assert.equal(decl(inbox,"next").body.statements.at(-1).expression.expression.getText(),"this.frames.popFront()");
  const consumer=decl(client,"open"), read=only(consumer,ts.isWhileStatement);
  assert.equal(read.statement.statements[0].declarationList.declarations[0].initializer.getText(),"await inbox.next()");
  assert.equal(read.statement.statements[1].getText(),"signal.throwIfAborted()");
  assert.equal(read.statement.statements[2].thenStatement.statements[0].getText(),"yield frame.value");
  const bodyRx=receive.body.statements, guarded=bodyRx[1].tryBlock.statements;
  assert.equal(guarded[0].expression.getText(),"typeof data !== 'string'");
  assert.equal(guarded[1].declarationList.declarations[0].initializer.getText(),"parseRemoteStreamServerMessage(data)");
  assert.equal(guarded[2].declarationList.declarations[0].initializer.getText(),"this.streams.get(frame.streamId)");
  assert.equal(guarded[3].getText(),"if (stream === undefined) return");
  assert.ok(ts.isThrowStatement(guarded[0].thenStatement));
  assert.equal(guarded[5].expression.getText(),"frame.type !== 'item'");
  assert.equal(call(bodyRx[1].catchClause,"this.failAll").arguments[0].getText(),"failure");
  // Preserve early-return, parse failure and post-push terminal control.
  const op=(node,sub)=>node.expression.getText().replace(sub[0],sub[1]);
  writeProgram([
    "function downlinkStage(same: boolean, textual: boolean, parsed: boolean, present: boolean, kind: string): string {",
    "  if ("+op(bodyRx[0],["socket !== this.socket","!same"])+") return 'ignore';",
    "  if ("+op(guarded[0],["typeof data !== 'string'","!textual"])+") return 'fail';",
    "  if (!parsed) return 'fail';",
    "  if ("+op(guarded[3],["stream === undefined","!present"])+") return 'ignore';",
    "  if ("+op(guarded[5],["frame.type","kind"])+") return 'terminal';",
    "  return 'item';","}"].join("\n")+"\n");
  const protocol=dsh("api/gateway/src/stream-protocol.ts");
  const parse=decl(protocol,"parseRemoteStreamServerMessage"), item=call(parse,"parseMessage").arguments[1].body.statements[0];
  assert.equal(item.expression.left.left.right.text,"item");
  assert.equal(item.thenStatement.statements[0].expression.expression.getText(),"value");
  assert.equal(decl(protocol,"validId").body.statements[0].expression.getText(),"typeof value === 'string' && value.length > 0");
  const cases=[];
  function keyed(n){if(ts.isCallExpression(n)&&n.expression.getText()==="exactKeys")cases.push(n.arguments[1].elements.map(e=>e.text));ts.forEachChild(n,keyed);}
  keyed(item);
  assert.deepEqual(cases,[["type","streamId"],["type","streamId","value"]]);
  assert.equal(decl(protocol,"exactKeys").body.statements.at(-1).expression.getText(),"keys.length === expected.length && expected.every(key => Object.hasOwn(value, key))");
  definitions.push("def clientItemTag := "+JSON.stringify(item.expression.left.left.right.text),"end HarnessSecurity.DownlinkWire");
  write(definitions.join("\n")+"\n");
};
