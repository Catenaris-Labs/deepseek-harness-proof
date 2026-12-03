// Translate the lexical Peer capture in the mux opener; check both consumers
// of the captured value against the pinned physical and logical handlers.
const assert=require("node:assert/strict");
module.exports=function extract({ts,dsh,decl,only,call,field,write,writeBinding}){
  const gw=dsh("api/gateway/src/index.ts"), ws=dsh("api/gateway/src/stream-server.ts");
  const host=dsh("host/webserver/src/index.ts"), token=dsh("host/authentication-token/src/index.ts");
  const args=n=>n.arguments.map(a=>a.getText());
  const reg=only(gw,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="route"&&n.initializer.getText().includes("mux.handleUpgrade"));
  assert.equal(field(reg.initializer,"auth").text,"required");
  assert.equal(field(reg.initializer,"path").getText(),"REMOTE_STREAM_MUX_PATH");
  assert.deepEqual(args(call(reg,"mux.handleUpgrade")),["req","socket","head","peer as PeerScope"]);
  const upgradeHook=(tree,name)=>only(tree,n=>ts.isCallExpression(n)&&n.expression.getText()===name&&
    ["upgrade","webserver/upgrade"].includes(n.arguments[0]?.text)).arguments[1];
  const entry=upgradeHook(host,"this.server.on");
  const delivery=call(entry,"route.handler");
  assert.deepEqual(args(delivery),["req","socket","head","admission.peer"]);
  assert.ok(delivery.parent.parent.parent.expression.getText()==="!socket.destroyed");
  const admission=call(entry,"this.authorize");
  assert.equal(admission.arguments[1].getText(),"route.auth");
  assert.equal(field(admission.arguments[0],"transport").text,"upgrade");
  const middleware=upgradeHook(token,"webCtx.on");
  const branch=middleware.body.statements.filter(ts.isIfStatement);
  const lines=[];
  function pred(name,params,expr,bindings){
    let condition=expr.getText();
    for(const [from,to] of Object.entries(bindings)){assert.ok(condition.includes(from));condition=condition.replaceAll(from,to);}
    lines.push("function "+name+"("+params+"): boolean { return "+condition+"; }");
  }
  assert.equal(branch[0].expression.getText(),"admittedPeer === undefined");
  assert.equal(branch[1].expression.right.text,"/api/remote.mux");
  assert.equal(branch[2].expression.getText(),"apiPeers.get(admittedPeer.id) !== admittedPeer");
  assert.equal(branch[2].thenStatement.statements[0].expression.right.getText(),"admittedPeer.id");
  pred("muxOperatorStops","active: boolean, aborted: boolean",branch[3].expression,{"admittedPeer.signal.aborted":"aborted"});
  assert.equal(branch[4].expression.getText(),"sockets.has(admittedPeer)");
  assert.ok(call(middleware,"sockets.set").pos<call(middleware,"admittedPeer.ctx.effect").pos);
  assert.ok(middleware.body.statements.at(-1).tryBlock.getText().includes("await next()"));

  // The route already matched and its required admission supplied a Peer.
  const matched = branch[2].thenStatement.statements;
  assert.ok(matched[0].thenStatement.getText().includes("socket.destroy()"));
  assert.equal(matched[1].getText(),"await next()");
  assert.ok(branch[3].thenStatement.getText().includes("socket.destroy()"));
  assert.ok(branch[4].thenStatement.getText().includes("socket.end("));
  const finalGuard=branch.at(-1);
  assert.equal(finalGuard.expression.getText(),"socket.destroyed");
  assert.ok(finalGuard.thenStatement.getText().includes("await release(); return"));
  lines.push("function muxContinues(same: boolean, cookieMatches: boolean, active: boolean, aborted: boolean, occupied: boolean, destroyed: boolean): boolean {",
    "  if (!same) return !cookieMatches;",
    "  if (muxOperatorStops(active, aborted)) return false;",
    "  if (occupied) return false;",
    "  return !destroyed;", "}");

  const handle=decl(ws,"handleUpgrade");
  const released=decl(handle,"release");
  assert.deepEqual(args(released.initializer),["websocket","peer"]);
  assert.equal(released.initializer.expression.getText(),"bindPeer");
  const early=only(handle,n=>ts.isIfStatement(n)&&n.expression.getText()==="release === undefined");
  assert.ok(ts.isReturnStatement(early.thenStatement));
  assert.equal(args(call(entry,"this.upgrades.get"))[0],"target.pathname");
  const go=call(entry,"this.ctx.waterfall");
  assert.equal(go.arguments[5].getText(),"admission.peer");
  assert.equal(go.arguments[6].body.statements.length,1);
  const bound=decl(handle,"bound").initializer;
  const params=bound.parameters.map(n=>n.name.getText());
  const names=["endpoint","payload","uplink","control","window"];
  assert.deepEqual(params,names);
  const actual=args(bound.body);
  assert.equal(bound.body.expression.getText(),"this.open");
  const types={endpoint:"E",payload:"V",uplink:"U",peer:"P",control:"C",window:"W"};
  for(const name of actual)assert.ok(Object.hasOwn(types,name));
  assert.equal(actual.length,6);
  const connection=decl(handle,"connection").initializer;
  assert.equal(connection.expression.getText(),"RemoteStreamMuxConnection");
  assert.equal(args(connection)[1],"bound");
  const cls=only(ws,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteStreamMuxConnection");
  const map=only(cls,n=>ts.isPropertyDeclaration(n)&&n.name.text==="streams");
  assert.ok(map.initializer.getText().startsWith("new Map"));
  const open=decl(cls,"openStream");
  assert.equal(open.body.statements[0].expression.getText(),"this.streams.has(message.streamId)");
  assert.deepEqual(args(call(open,"this.pump")),["message.streamId","message.endpoint","message.payload","active"]);
  const insert=call(open,"this.streams.set"), remove=call(open,"this.streams.delete");
  assert.deepEqual(args(insert),["message.streamId","active"]);
  assert.deepEqual(args(remove),["message.streamId"]);
  assert.deepEqual(args(call(open,"done.then")),["remove","remove"]);
  assert.ok(insert.pos<call(open,"this.pump").pos);
  assert.equal(map.modifiers?.some(x=>x.kind===ts.SyntaxKind.StaticKeyword),false);
  const pump=call(decl(cls,"pump"),"this.open");
  assert.deepEqual(args(pump).slice(0,4),["endpoint","payload","active.inbox","active.abort"]);
  const listen=decl(gw,"listen");
  assert.deepEqual(args(call(listen,"this.openWireStream")),["endpoint","payload","uplink","peer","control.signal","control","window"]);
  const wire=decl(gw,"openWireStream");
  assert.equal(wire.body.statements[0].expression.right.getText(),"REMOTE_EVENT_STREAM_ENDPOINT");
  assert.deepEqual(args(call(wire,"remoteRequest")),["endpoint","payload","signal","peer"]);
  assert.deepEqual(args(call(wire,"this.openRemoteEvents")),["payload","signal","peer"]);
  assert.equal(call(decl(gw,"openStream"),"this.prepareInvocation").arguments[0].getText(),"request");
  const recv=decl(cls,"receive");
  const branches=only(recv,ts.isSwitchStatement).caseBlock.clauses.filter(ts.isCaseClause);
  const operations=branches.map(c=>{
    const tag=c.expression.text;
    if(tag==="open")assert.deepEqual(args(call(c,"this.openStream")),["message"]);
    else {
      assert.deepEqual(args(call(c,"this.streams.get")),["message.streamId"]);
      const expected={item:"inbox.push",end:"inbox.end",cancel:"stop"}[tag];
      assert.ok(expected&&c.getText().includes("?."+expected+"("));
      if(tag==="item"){
        const push=only(c,n=>ts.isCallExpression(n)&&n.expression.getText().endsWith("?.inbox.push"));
        assert.equal(push.arguments[0].getText(),"message.value");
      }
    }
    return tag;
  });
  assert.deepEqual(operations,["open","item","end","cancel"]);
  const proto=dsh("api/gateway/src/stream-protocol.ts");
  const constant=k=>JSON.stringify(decl(proto,k).initializer.text);
  write(lines.join("\n")+"\n");
  writeBinding(["namespace HarnessSecurity.MuxBinding",
    "def path := "+constant("REMOTE_STREAM_MUX_PATH"),"def events := "+constant("REMOTE_EVENT_STREAM_ENDPOINT"),
    "def bind {E V U P C W R : Type} (peer : P) (opener : E → V → U → P → C → W → R) : E → V → U → C → W → R :=",
    "  fun "+params.join(" ")+" => opener "+actual.join(" "),
    "end HarnessSecurity.MuxBinding"].join("\n")+"\n");
};
