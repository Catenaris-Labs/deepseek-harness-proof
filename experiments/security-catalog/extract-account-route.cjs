const assert = require("node:assert/strict");

module.exports = function ({ts,dsh,decl,only,call,field,lower,write}) {
  const base="account/deepseek-account/src/";
  const provider=dsh(base+"index.ts"), protocol=dsh(base+"protocol.ts"), details=dsh(base+"details.ts");
  const logout=dsh(base+"logout.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const method=name=>only(provider,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const defaults=decl(provider,"Config").initializer.arguments[0];
  const defaultOf=key=>field(defaults,key).arguments[0].getText();
  const configNames={origin:"platformOrigin",harnessOrigin:"harnessOrigin"};
  const ops=[
    ["profile","getDetail","readAccountDetail","requestAccount"],["balance","getDetail","readAccountDetail","requestAccount"],
    ["list","getNotifications","readNotifications","requestNotifications"],
    ["content","getNotificationContent","readNotificationContent","requestNotificationContent"],
    ["event","reportNotificationEvent","sendNotificationEvent","requestNotificationEvent"],
    ["logout","revoke","revokeAccount","logoutAccount"]
  ];
  const specs=[];
  for(const [name,entry,dispatch,request] of ops) {
    const from=call(method(entry),dispatch);
    const origin=from.arguments[name==="profile"||name==="balance"?1:0].getText().replace("this.","");
    assert.ok(Object.hasOwn(configNames,origin));
    const arg=from.arguments[name==="profile"||name==="balance"?2:1];
    assert.equal(arg.getText(),name==="logout"?"token":"stored.token");
    const raw=call(decl(protocol,request),"platformRequest");
    const url=raw.arguments[0];
    assert.equal(url.templateSpans[0].expression.getText(),"origin");
    const query=url.templateSpans[1];
    let path=url.templateSpans[0].literal.text;
    if(request==="requestAccount") {
      assert.equal(query.expression.getText(),"path");
      path=field(field(decl(details,"queries").initializer,name),"path").text;
    }else if(query) {
      assert.equal(query.expression.getText(),"encodeURIComponent(id)");
      assert.equal(query.literal.text,"");
    }
    specs.push({name,origin:defaultOf(configNames[origin]),path,verb:field(raw.arguments[1],"method").text});
  }
  const grant=method("readCurrentGrant"),read=call(grant,"this.ctx.credentials.readRecord");
  assert.equal(compact(read.arguments[0]),"KEY");
  const guard=only(grant,n=>ts.isIfStatement(n)&&n.expression.getText().includes("parsed.data.issuer"));
  const providerFetch=decl(protocol,"platformRequest");
  const fetchCall=call(providerFetch,"fetch");
  assert.equal(compact(fetchCall.arguments[1]),"{...init,redirect:'error',signal}");
  assert.equal(compact(decl(protocol,"accountHeaders").body),"{return{...headers,[ACCOUNT_TOKEN_HEADER]:token}}");
  const fields=call(decl(protocol,"requestNotificationEvent"),"JSON.stringify");
  assert.equal(compact(fields.arguments[0]),"{notification_id:id,type:event}");
  const retry=decl(logout,"revokeAccount");
  const loop=only(retry,ts.isForStatement);
  assert.equal(compact(loop.condition),"attempt<=policy.maxRetries");
  assert.equal(compact(call(retry,"logoutAccount").arguments[1]),"token");
  const cancel=decl(protocol,"callerCancelled");
  const signout=method("signOut");
  const deleted=call(signout,"this.ctx.credentials.deleteRecord"),revoke=call(signout,"this.revoke");
  assert.ok(deleted.end<revoke.getStart());
  assert.equal(deleted.parent.kind,ts.SyntaxKind.AwaitExpression);
  assert.equal(revoke.arguments[0].getText(),"parsed.data.token");
  assert.equal(compact(call(method("revoke"),"revokeAccount").arguments[0]),"this.origin");
  const client=dsh(base+"client-metadata.ts");
  const object=decl(client,"platformClientHeaders").body.statements[0].expression;
  assert.deepEqual(object.properties.map(n=>n.name?.text??compact(n)),[
    "x-client-bundle-id","x-client-platform","...desktopClientHeaders(platform)","x-client-version","x-client-locale","x-client-timezone-offset"]);
  const clientField=key=>object.properties.find(p=>p.name?.text===key).initializer;
  assert.equal(clientField("x-client-platform").text,"web");
  assert.equal(clientField("x-client-bundle-id").text,"");
  assert.equal(compact(clientField("x-client-version")),"client.version");
  assert.equal(compact(clientField("x-client-locale")),"platformWireLocale(client.locale)");
  assert.equal(compact(clientField("x-client-timezone-offset")),"String(client.timezoneOffsetSeconds)");
  const logShapes=[];
  function logs(n){if(ts.isCallExpression(n)&&n.expression.getText()==="console.error")
    logShapes.push(n.arguments[1].properties.map(p=>p.name.text));ts.forEachChild(n,logs);}
  logs(providerFetch);
  assert.deepEqual(logShapes,[["path","errorCode","aborted"],["path","status","errorCode"],["path","status","errorCode"],
    ["path","status","stage","code","bizCode","issues","errorCode"]]);
  const out=[];
  const fn=(name,params,type,expr)=>out.push("function "+name+"("+params+"): "+type+" { return "+expr+"; }");
  for(const key of ["origin","path","verb"]){
    const expr=s=>key==="origin"?s[key]:JSON.stringify(s[key]);
    fn("ac"+key[0].toUpperCase()+key.slice(1),"op: string","string",
      specs.slice(0,-1).map(s=>"op === "+JSON.stringify(s.name)+" ? "+expr(s)+" : ").join("")+expr(specs.at(-1)));
  }
  fn("acIssuerMismatch","issuer: string, platform: string","boolean",lower(guard.expression,{"parsed.data.issuer":"issuer","this.origin":"platform"}));
  fn("acHeader","","string",decl(protocol,"ACCOUNT_TOKEN_HEADER").initializer.getText());
  fn("acRedirect","","string",field(fetchCall.arguments[1],"redirect").getText());
  fn("acSilent","aborted: boolean, timeout: boolean","boolean",
    lower(cancel.body.statements.at(-1).expression,{"signal.aborted":"aborted","reason instanceof Error && reason.name === 'TimeoutError'":"timeout"}));
  const schemaFields=decl(provider,"grant").initializer.arguments[0];
  assert.equal(compact(field(schemaFields,"token")),"z.string().min(1)");
  assert.equal(compact(field(schemaFields,"issuer")),"z.url()");
  fn("acGrantVersion","","number",field(schemaFields,"version").arguments[0].getText());
  fn("acLimit","","number",defaultOf("logoutMaxRetries"));
  const size=only(providerFetch,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("size > "));
  fn("acOversize","bytes: number","boolean",lower(size.expression,{"size":"bytes"}));
  write(out.join("\n")+"\n");
};
