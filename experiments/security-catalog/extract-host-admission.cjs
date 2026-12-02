// Project the synchronous connection verifier registry and required web route.
// Clock, transport trust and credential-verifier results are sampled inputs.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,call,webProfile,write,writeData}) {
  const registry=decl(dsh("client/connection/src/authentication.ts"),"authenticate");
  const host=dsh("client/connection/src/rpc-host.ts");
  const web=dsh("host/webserver/src/index.ts");
  const token=dsh("host/authentication-token/src/index.ts");
  assert.ok(webProfile.includes("name: '@deepseek-ai/dsh-host-authentication-token'"));
  const lines=[];
  function guard(name, params, node, fields) {
    let code=node.getText();
    for (const [from,to] of Object.entries(fields)) {
      assert.ok(code.includes(from),from);
      code=code.replaceAll(from,to);
    }
    lines.push("function "+name+"("+params+"): boolean { return "+code+"; }");
  }
  const [entry,failed,loop,exhausted]=registry.body.statements;
  assert.equal(registry.body.statements.length,4);
  assert.equal(failed.getText(),"let failed = false");
  assert.equal(loop.expression.getText(),"[...this.providers]");
  assert.equal(loop.initializer.getText(),"const entry");
  const [skip,local,verify,again,accept]=loop.statement.statements;
  assert.equal(loop.statement.statements.length,5);
  assert.equal(skip.expression.getText(),"!this.providers.has(entry)");
  assert.ok(ts.isContinueStatement(skip.thenStatement));
  assert.equal(local.declarationList.declarations[0].name.getText(),"peer");
  assert.equal(verify.tryBlock.statements[0].getText(),"peer = entry.provider.authenticate(request)");
  assert.equal(verify.catchClause.block.statements.at(-1).getText(),"failed = true");
  assert.equal(again.expression.getText(),entry.expression.getText());
  assert.equal(again.thenStatement.getText(),entry.thenStatement.getText());
  guard("hostUnavailable","disposed: boolean, ownerGone: boolean, aborted: boolean, destroyed: boolean",
    entry.expression,{"this.disposed":"disposed","this.owner.fiber.uid === null":"ownerGone","request.signal?.aborted":"aborted","request.socket?.destroyed":"destroyed"});
  guard("hostAccept","registered: boolean, present: boolean, peerAborted: boolean",accept.expression,
    {"this.providers.has(entry)":"registered","peer !== undefined":"present","peer.signal.aborted":"peerAborted"});
  assert.equal(accept.thenStatement.expression.getText(),"{ peer }");
  const reject=entry.thenStatement.expression.properties[0].initializer;
  const last=exhausted.expression.properties[0].initializer;
  assert.equal(last.condition.getText(),"failed");
  const authz=decl(web,"authorize");
  const [policy,deny,admitted,allowed,done]=authz.body.statements;
  assert.equal(authz.body.statements.length,5);
  assert.equal(policy.declarationList.declarations[0].initializer.getText(),"this.authPolicy(auth, request)");
  assert.equal(decl(web,"authPolicy").body.statements[0].expression.whenFalse.getText(),"auth ?? 'required'");
  assert.equal(admitted.declarationList.declarations[0].initializer.left.getText(),"this.ctx.bail(this, 'webserver/authorize', request, policy)");
  assert.equal(done.expression.getText(),"admission");
  const hook=only(host,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0]?.text==="webserver/authorize").arguments[1];
  const [facts,trusted,anon,reg,result]=hook.body.statements;
  assert.equal(facts.declarationList.declarations[0].initializer.getText(),"{ ...request, url: request.url.href }");
  assert.equal(trusted.expression.getText(),"!this.isTrustedRequest(facts)");
  assert.equal(reg.declarationList.declarations[0].initializer.getText(),"this.authentication.authenticate(facts)");
  assert.equal(result.expression.whenFalse.getText(),"{ kind: 'allow', peer: admission.peer }");
  assert.equal(result.expression.whenTrue.getText(),"{ kind: 'deny', status: admission.rejection }");
  guard("hostAnon","policy: string",anon.expression,{});
  guard("hostDeny","policy: string",deny.expression,{});
  assert.equal(allowed.expression.getText(),"admission.kind === 'allow'");
  const [noPeer,deadPeer]=allowed.thenStatement.statements;
  guard("hostPeerRequired","policy: string, absent: boolean",noPeer.expression,{"admission.peer === undefined":"absent"});
  assert.equal(deadPeer.expression.getText(),"admission.peer?.signal.aborted");
  const fallback=admitted.declarationList.declarations[0].initializer.right;
  assert.ok(fallback.getText().includes("policy === 'anonymous' ? { kind: 'allow' }"));
  const handler=only(web,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="handle"&&n.initializer?.getText().includes("this.responderFor")).initializer;
  const boundary=only(handler,ts.isTryStatement).tryBlock.statements;
  const [request,admit,cancel,refused,delivery]=boundary;
  assert.equal(boundary.length,5);
  assert.equal(admit.declarationList.declarations[0].initializer.getText(),"this.authorize(request, responder.auth)");
  assert.equal(refused.expression.getText(),"admission.kind === 'deny'");
  assert.ok(ts.isReturnStatement(refused.thenStatement.statements.at(-1)));
  assert.ok(ts.isReturnStatement(cancel.thenStatement));
  guard("hostCarrierGone","aborted: boolean, destroyed: boolean",cancel.expression,
    {"abort.signal.aborted":"aborted","request.socket?.destroyed":"destroyed"});
  assert.equal(delivery.expression.getText(),"'resource' in responder");
  for(const method of ["this.serveResource","responder.handler"]) {
    const deliver=call(delivery,method);
    assert.equal(deliver.arguments.at(-1).getText(),"admission.peer");
  }
  const builtIn=only(token,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="authenticate");
  const [secure,browser,api,pick]=builtIn.body.statements;
  assert.equal(secure.declarationList.declarations[0].initializer.getText(),"ctx.get('webServer')?.protocol === 'https:'");
  assert.equal(browser.expression.getText(),"auth.isAuthenticated(request, secure)");
  assert.equal(browser.thenStatement.expression.getText(),"peer");
  assert.equal(api.declarationList.declarations[0].initializer.getText(),"auth.authenticateApi(request, secure)");
  assert.equal(pick.expression.getText(),"id === undefined ? undefined : apiPeers.get(id)");
  assert.equal(decl(token,"peer").initializer.getText(),"ctx.connection.createPeer({ principal: { kind: 'owner' } })");
  assert.ok(decl(token,"apiPeer").initializer.getText().includes("principal: { kind: 'owner' }"));
  const cookies=dsh("host/authentication-token/src/browser-auth.ts");
  const read=decl(cookies,"authenticate");
  const clauses=read.body.statements.filter(ts.isIfStatement);
  assert.equal(clauses.length,4);
  assert.equal(clauses[0].expression.getText(),"authority === undefined || rawCookie === undefined");
  assert.equal(clauses[1].expression.getText(),"value === undefined");
  assert.equal(clauses[2].expression.getText(),"payload === undefined || payload.authority !== authority");
  assert.equal(call(read,"decodeCookie").getText(),"decodeCookie(value, this.secret)");
  assert.equal(read.body.statements.at(-1).getText(),"return payload");
  guard("hostBadTime","issued: number, expires: number, now: number, maxAge: number",clauses[3].expression,
    {"payload.issuedAt":"issued","payload.expiresAt":"expires","this.maxAgeMilliseconds":"maxAge"});
  const decoded=decl(cookies,"decodeCookie"), mac=decl(decoded,"expectedSignature");
  assert.equal(mac.initializer.getText(),"signature(secret, body)");
  const badMac=only(decoded,n=>ts.isIfStatement(n)&&n.expression.getText().includes("timingSafeEqual"));
  guard("hostBadMac","actualLength: number, expectedLength: number, equalBytes: boolean",badMac.expression,{
    "actualSignature.byteLength":"actualLength","expectedSignature.byteLength":"expectedLength",
    "timingSafeEqual(actualSignature, expectedSignature)":"equalBytes"});
  assert.ok(ts.isReturnStatement(badMac.thenStatement)&&badMac.thenStatement.expression.getText()==="undefined");
  let parser=call(decoded,"JSON.parse");
  while(parser.parent!==decoded.body) parser=parser.parent;
  assert.ok(decoded.body.statements.indexOf(badMac)<decoded.body.statements.indexOf(parser));
  assert.equal(decl(cookies,"isAuthenticated").body.statements[0].expression.getText(),
    "this.authenticate(request, secure)?.version === COOKIE_PAYLOAD_VERSION");
  assert.equal(decl(cookies,"authenticateApi").body.statements.at(-1).expression.getText(),
    "payload?.version === 2 ? payload.id : undefined");
  const shape=only(decoded,n=>ts.isIfStatement(n)&&n.expression.getText().includes("decoded.id.length"));
  assert.equal(shape.expression.getText(),"typeof decoded.id !== 'string' || decoded.id.length === 0");
  assert.equal(decl(cookies,"signature").body.statements[0].expression.getText(),"createHmac('sha256', secret).update(body).digest()");
  const code=n=>{assert.ok(ts.isNumericLiteral(n));return n.text;};
  const status=s=>code(s.expression.properties.find(p=>p.name.text==="status").initializer);
  write(lines.join("\n")+"\n");
  writeData(["namespace HarnessSecurity.HostStatus","def stopped : Nat := "+code(reject),
    "def empty : Nat := "+code(last.whenFalse),"def verifierError : Nat := "+code(last.whenTrue),
    "def untrusted : Nat := "+status(trusted.thenStatement),"def denied : Nat := "+status(deny.thenStatement),
    "def required : Nat := "+status(noPeer.thenStatement),"def deadPeer : Nat := "+status(deadPeer.thenStatement),
    "end HarnessSecurity.HostStatus"].join("\n")+"\n");
};
