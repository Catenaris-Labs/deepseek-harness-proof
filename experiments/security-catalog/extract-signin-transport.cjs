const assert = require("node:assert/strict");

module.exports = function extract({ts,dsh,decl,only,call,field,lower}) {
  const account = dsh("account/deepseek-account/src/index.ts");
  const protocol = dsh("account/deepseek-account/src/protocol.ts");
  const run = decl(account,"run"), cancel = decl(account,"cancelRequest");
  const compact = n => n.getText().replace(/\s+/g,"");
  const output = [];
  function fn(name,args,type,expr) {
    output.push("function "+name+"("+args+"): "+type+" { return "+expr+"; }");
  }
  for (const n of ["state","verifier"])
    assert.equal(compact(decl(run,n).initializer),"randomBytes(32).toString('base64url')");
  assert.equal(compact(decl(run,"challenge").initializer),"createHash('sha256').update(verifier).digest('base64url')");
  const handler = call(run,"this.ctx.on").arguments[1].body;
  assert.equal(compact(decl(run,"callbackOrigin").initializer),"newURL(attempt.origin)");
  const parsers = handler.statements.filter(ts.isTryStatement);
  assert.deepEqual(parsers.map(p=>[compact(p.tryBlock),compact(p.catchClause.block)]),[
    ["{receivedOrigin=newURL(`http://${req.headers.host??''}`)}","{awaitnext();return}"],
    ["{url=newURL(req.url??'/',callbackOrigin)}","{res.writeHead(400,{'cache-control':'no-store'}).end();return}"],
  ]);
  const guards = handler.statements.filter(ts.isIfStatement);
  assert.equal(guards.length,4);
  const [host,route,input,stale] = guards;
  assert.equal(compact(host.expression),"receivedOrigin.href!==callbackOrigin.href");
  fn("loginWrongRoute","origin: string, expected: string, path: string","boolean",
    lower(route.expression,{"url.origin":"origin","callbackOrigin.origin":"expected","url.pathname":"path"}));
  assert.equal(compact(decl(handler,"validState").initializer),
    "Buffer.byteLength(receivedState)===Buffer.byteLength(state)&&timingSafeEqual(Buffer.from(receivedState),Buffer.from(state))");
  assert.equal(compact(decl(handler,"receivedCode").initializer),"url.searchParams.get('code')");
  assert.equal(compact(decl(handler,"receivedState").initializer),"url.searchParams.get('state')??''");
  fn("loginRejectInput","verb: string, validState: boolean, hasCode: boolean, states: number, codes: number","boolean",
    lower(input.expression,{"req.method":"verb","!receivedCode":"!hasCode","url.searchParams.getAll('state').length":"states",
      "url.searchParams.getAll('code').length":"codes"}));
  fn("loginStaleCallback","aborted: boolean, occupied: boolean, phase: string","boolean",
    lower(stale.expression,{"signal.aborted":"aborted","attempt.callback !== undefined":"occupied","attempt.view.phase":"phase"}));
  for (const [node,expected] of [[host,"awaitnext();return"],[route,"awaitnext();return"],
    [input,"res.writeHead(400,{'cache-control':'no-store'}).end();return"],
    [stale,"res.writeHead(410,{'cache-control':'no-store'}).end();return"]])
    assert.equal(node.thenStatement.statements.map(compact).join(""),expected);
  assert.deepEqual(handler.statements.slice(-2).map(compact),["attempt.callback=res","code.resolve(receivedCode)"]);
  assert.equal(compact(only(run,n=>ts.isVariableDeclaration(n) && n.name.getText()==="receivedCode" && ts.isAwaitExpression(n.initializer)).initializer),"awaitcode.promise");
  assert.equal(compact(decl(run,"redirectUri").initializer),"`${attempt.origin}/oauth/callback`");
  const result = decl(run,"result").parent.parent;
  const statements = result.parent.statements;
  const at = statements.indexOf(result);
  const before = statements.slice(at-6,at);
  assert.deepEqual(before.slice(0,3).map(compact),[
    "constreceivedCode=awaitcode.promise","signal.throwIfAborted()","this.update(attempt,{phase:'exchanging'})",
  ]);
  assert.equal(compact(before[3]),"constdeviceRecord=awaitthis.ctx.credentials.modifyRecord(DEVICE,current=>Promise.resolve(current===undefined?{kind:'grant',payload:{id:randomUUID()}}:undefined))");
  const check = before[4];
  assert.ok(ts.isIfStatement(check) && !check.elseStatement);
  assert.equal(compact(check.thenStatement),"thrownewPlatformAuthError('storage')");
  fn("loginDeviceRejected","kind: string","boolean",lower(check.expression,{"deviceRecord?.kind":"kind"}));
  assert.equal(compact(before[5]),"constidentity=device.parse(deviceRecord.payload)");
  assert.equal(compact(decl(account,"device").initializer),"z.object({id:z.uuid()})");
  const operands = new Map(Object.entries({
    challenge:"challenge",state:"state",redirectUri:"redirectUri","attempt.locale":"locale",
    "attempt.loginSource":"source",receivedCode:"code",verifier:"verifier","identity.id":"deviceId",
    "`${platform()}-${arch()}`":"model","deviceOsVersion()":"os",authorizeId:"id",
  }));
  for (const [name,owner,route,args] of [
    ["Init",run,"auth_init",["challenge","state","redirectUri","locale","source"]],
    ["Exchange",run,"auth_exchange",["code","verifier","redirectUri","deviceId","model","os"]],
    ["Cancel",cancel,"auth_cancel",["id","verifier"]],
  ]) {
    const request = only(owner,n=>ts.isCallExpression(n) && n.expression.getText()==="this.request" && n.arguments[0]?.text===route);
    const [method,object,signal,headers] = request.arguments;
    assert.equal(signal.getText(),owner===cancel?"this.logoutLifetime.signal":"signal");
    assert.equal(headers.getText(),owner===cancel?"headers":"attempt.clientHeaders");
    fn("login"+name+"Route","","string",method.getText());
    const terms = object.properties.flatMap(p=>{
      assert.ok(ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p));
      const val = p.initializer ?? p.name;
      const expr = ts.isStringLiteral(val)?JSON.stringify(val.text):operands.get(val.getText());
      assert.ok(expr,val.getText());
      return [JSON.stringify(p.name.text),expr];
    });
    fn("login"+name+"Body",args.map(a=>a+": string").join(", "),"string[]","["+terms.join(", ")+"]");
  }
  const cleanup = call(run,"this.cancelRequest");
  assert.deepEqual(cleanup.arguments.map(compact),["authorizeId","verifier","attempt.clientHeaders"]);
  assert.equal(compact(call(run,"this.cancelRequest").parent.parent.expression),"signal.aborted&&authorizeId!==undefined");
  assert.equal(compact(cancel.body.statements[0]),"if(this.closed)return");
  const req = decl(account,"request");
  assert.equal(compact(call(req,"requestPlatform")),
    "requestPlatform(this.origin,method,body,AbortSignal.any([signal,AbortSignal.timeout(this.requestTimeout)]),{...this.requestHeaders,...headers})");
  const post = call(decl(protocol,"requestPlatform"),"platformRequest");
  const template = post.arguments[0];
  assert.deepEqual(template.templateSpans.map(s=>s.expression.getText()),["origin","method"]);
  fn("loginTarget","origin: string, route: string","string",
    [JSON.stringify(template.head.text),"origin",JSON.stringify(template.templateSpans[0].literal.text),"route",
      JSON.stringify(template.templateSpans[1].literal.text)].join(" + "));
  const options = post.arguments[1];
  assert.equal(compact(field(options,"body")),"JSON.stringify(body)");
  fn("loginVerb","","string",field(options,"method").getText());
  const fetch = call(decl(protocol,"platformRequest"),"fetch");
  assert.equal(compact(fetch),"fetch(url,{...init,redirect:'error',signal})");
  fn("loginRedirect","","string",field(fetch.arguments[1],"redirect").getText());
  require("./extract-signin-fetch.cjs")({ts,only,decl,call,lower,fn});
  return output.join("\n")+"\n";
};
