const assert = require("node:assert/strict");

module.exports = function extract({ts,dsh,decl,only,call,field,lower}) {
  const src = dsh("account/deepseek-account/src/index.ts");
  const protocol = dsh("account/deepseek-account/src/protocol.ts");
  const auth = dsh("credentials/authorization/src/index.ts");
  const run = decl(src,"run"), start = decl(src,"startSignIn"), begin = decl(auth,"begin");
  const text = n => n.getText().replace(/\s+/g,"");
  const contains = (node,needle) => assert.ok(text(node).includes(needle),needle);
  const literal = n => {assert.ok(ts.isStringLiteral(n)); return JSON.stringify(n.text);};
  const code = [];
  function fn(name,args,type,body) {code.push("function "+name+"("+args+"): "+type+" { return "+body+"; }");}
  const key = decl(src,"KEY").initializer;
  assert.equal(key.expression.getText(),"credentialKey");
  contains(decl(dsh("credentials/credentials/src/index.ts"),"credentialKey"),'returnbrandString<CredentialKey>(`${scope}/${id}`)');
  fn("signInKey","","string",key.arguments.map(literal).join(' + "/" + '));
  const schema = field(decl(protocol,"exchange").initializer.arguments[0],"token");
  assert.equal(schema.expression.getText(),"z.string().regex");
  const re = /^\/\^\[\\x([\da-f]{2})-\\x([\da-f]{2})\]\+\$\/$/i.exec(schema.arguments[0].getText());
  assert.ok(re,"exchange token character class");
  fn("signInTokenChar","n: number","boolean",parseInt(re[1],16)+" <= n && n <= "+parseInt(re[2],16));
  const browser = decl(protocol,"browserUrl");
  const allowed = decl(browser,"allowedOrigin").initializer;
  fn("signInOrigin","peer: string, origin: string, rewrite: boolean, protocol: string","boolean",
    lower(allowed,{"url.origin":"peer","rewriteOrigin":"rewrite","url.protocol":"protocol"}));
  const rejected = only(browser,n=>ts.isIfStatement(n) && n.expression.getText().includes("!allowedOrigin"));
  fn("signInBadPage","allowed: boolean, actual: string, path: string, user: boolean, password: boolean, fragment: boolean","boolean",
    lower(rejected.expression,{"allowedOrigin":"allowed","url.pathname":"actual","url.username":"user","url.password":"password","url.hash":"fragment"}));
  const result = decl(run,"result").initializer;
  assert.equal(result.expression.getText(),"exchange.safeParse");
  assert.equal(result.arguments[0].expression.arguments[0].text,"auth_exchange");
  const store = call(run,"session.commit").arguments[0], payload = field(store,"payload");
  assert.deepEqual(store.properties.map(p=>p.name.text),["kind","payload"]);
  assert.deepEqual(payload.properties.map(p=>p.name.text),["version","token","issuer"]);
  fn("signInRecordKind","","string",literal(field(store,"kind")));
  fn("signInRecordVersion","","number",field(payload,"version").getText());
  fn("signInRecordToken","token: string","string",lower(field(payload,"token"),{"result.data.token":"token"}));
  fn("signInRecordIssuer","origin: string","string",lower(field(payload,"issuer"),{"this.origin":"origin"}));
  const phases=[];
  function collect(n) {
    if (ts.isCallExpression(n) && n.expression.getText()==="this.update")
      phases.push(field(n.arguments[1],"phase"));
    ts.forEachChild(n,collect);
  }
  collect(run); collect(start);
  assert.equal(phases.length,5);
  phases.slice(0,3).forEach((p,i)=>fn(["signInWaiting","signInExchanging","signInCommitting"][i],"","string",literal(p)));
  fn("signInEndPhase","status: string","string",lower(phases[3],{"outcome.status":"status"}));
  fn("signInErrorPhase","code: string","string",phases[4].getText());
  const anchor=decl(run,"completionUrl");
  const sequence=anchor.parent.parent.parent.statements;
  const first=sequence.findIndex(n=>text(n).startsWith("constresult=exchange.safeParse"));
  const suffix=sequence.slice(first).map(text);
  assert.equal(suffix.length,11);
  assert.ok(suffix[1].startsWith("if(!result.success)this.rejectPayload('auth_exchange',result.error)"));
  assert.equal(suffix[2],"constcompletionUrl=newURL(browserUrl(result.data.authorized_url,this.origin,'/dsh/authorized',this.rewriteBrowserOrigin))");
  assert.deepEqual(suffix.slice(3,7),["completionUrl.searchParams.set('login_source',attempt.loginSource)",
    "attempt.completionUrl=completionUrl.href","if(Date.now()>=expiresAt)deadline.abort()","signal.throwIfAborted()"]);
  const user=sequence[first+7];
  assert.equal(text(user.expression),"result.data.user!=null");
  assert.ok(!user.elseStatement && user.thenStatement.statements.length===1);
  const cache=user.thenStatement.statements[0];
  assert.deepEqual(cache.tryBlock.statements.map(text),[
    "attempt.initialProfile={token:result.data.token,value:{status:'ready',value:profile(result.data.user)}}",
  ]);
  assert.ok(!cache.finallyBlock && cache.catchClause.block.statements.length===0);
  assert.equal(suffix[8],"this.update(attempt,{phase:'committing'})");
  assert.equal(suffix[9],"clearTimeout(timer)");
  assert.ok(suffix[10].endsWith("catch{thrownewPlatformAuthError('storage')}"));
  contains(run,"if(deadline.signal.aborted)thrownewPlatformAuthError('expired')");
  const attempt = only(auth,n=>ts.isMethodDeclaration(n) && n.name.getText()==="attempt");
  const commit = only(attempt, n=>ts.isPropertyAssignment(n)&&n.name.getText()==="commit").initializer.body;
  assert.deepEqual(commit.statements.map(text),["signal.throwIfAborted()","constattempt=this.running.get(flow.key)",
    "if(attempt===undefined||attempt.controller.signal!==signal){thrownewAuthorizationError('authorizationattemptisnolongeractive','CANCELLED')}",
    "attempt.committing=true","awaitthis.ctx.credentials.modifyRecord(flow.key,()=>Promise.resolve(record))"]);
  const stale = commit.statements[2].expression;
  fn("signInStale","active: boolean, same: boolean","boolean",lower(stale,
    {"attempt === undefined":"!active","attempt.controller.signal !== signal":"!same"}));
  contains(begin,"if(running!==undefined&&!running.committing)controller.abort(request.signal?.reason)");
  contains(decl(auth,"cancel"),"if(running!==undefined&&!running.committing)running.controller.abort()");
  assert.equal(text(decl(attempt,"observed").initializer),"{declined:false,committed:false}");
  contains(attempt,"if(key===flow.key)observed.committed=true");
  const unwatch = decl(attempt,"unwatch").initializer;
  assert.equal(unwatch.expression.getText(),"this.ctx.on");
  assert.equal(unwatch.arguments[0].text,"credentials/record-updated");
  contains(attempt,"if(signal.aborted||observed.declined)return{status:'cancelled'}");
  contains(attempt,"if(!observed.committed){thrownewAuthorizationError(");
  contains(attempt,"conststored=awaitthis.ctx.credentials.describeRecord(flow.key)if(!stored.configured){throw");
  assert.equal(text(attempt.body.statements.at(-1)),"return{status:'authorized'}");
  contains(begin,"letsettlement:AuthorizationSettlement='failed'");
  contains(begin,"settlement=outcome.statusreturnoutcome");
  assert.deepEqual(only(begin,ts.isTryStatement).finallyBlock.statements.slice(-2).map(text),
    ["this.running.delete(key)","this.settle(key,settlement)"]);
  contains(decl(auth,"settle"),"listener(key,settlement)");
  contains(start,"this.ctx.authorization.begin({key:KEY,signal:attempt.controller.signal,");
  contains(start,"constcode=errorinstanceofPlatformAuthError?error.code:'protocol'");
  contains(start,"attempt.callback?.writeHead(302,{location:attempt.completionUrl,'cache-control':'no-store'}).end()");
  contains(start,"elseattempt.callback?.writeHead(204,{'cache-control':'no-store'}).end()");
  const failed=decl(src,"finishFailedCallback");
  contains(failed,"if(attempt.loginSource==='web')");
  contains(failed,"attempt.callback?.writeHead(200,");
  contains(failed,"attempt.callback?.writeHead(204,{'cache-control':'no-store'}).end()");
  // Lower the rendered callback, including every header value and the HTML
  // body. Only these explicitly bound public variables can reach a template.
  const msg=decl(failed,"message").initializer;
  fn("signInFailureMessage","locale: string","string",lower(msg,{"attempt.locale":"locale"}));
  function expression(n) {
    if (ts.isStringLiteralLike(n)) return JSON.stringify(n.text);
    if (ts.isIdentifier(n) && ["nonce","message"].includes(n.text)) return n.text;
    if (ts.isConditionalExpression(n) && n.condition.getText()==="attempt.locale === 'zh_CN'")
      return "(locale === 'zh_CN' ? "+literal(n.whenTrue)+" : "+literal(n.whenFalse)+")";
    if (ts.isBinaryExpression(n) && n.operatorToken.kind===ts.SyntaxKind.PlusToken)
      return expression(n.left)+" + "+expression(n.right);
    if (ts.isTemplateExpression(n)) return [JSON.stringify(n.head.text),...n.templateSpans.flatMap(s=>
      [expression(s.expression),JSON.stringify(s.literal.text)])].join(" + ");
    if (n.getText()==="attempt.completionUrl") return "location";
    throw Error("Unrecognized expression in browser callback: "+n.getText());
  }
  const head=(root,status)=>only(root,n=>ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) &&
    n.expression.name.text==="writeHead" && n.arguments[0]?.text===String(status));
  const html=head(failed,200),redirect=head(start,302),empty=head(start,204);
  assert.equal(text(head(failed,204).arguments[1]),text(empty.arguments[1]));
  const end=html.parent.parent;
  assert.ok(ts.isCallExpression(end) && end.expression.name.text==="end" && end.arguments.length===1);
  fn("signInFailureHtml","locale: string, message: string, nonce: string","string",expression(end.arguments[0]));
  function headers(call) {
    return "["+call.arguments[1].properties.flatMap(p=>{
      assert.ok(ts.isPropertyAssignment(p));
      return [JSON.stringify(p.name.text),expression(p.initializer)];
    }).join(",")+"]";
  }
  code.push("function signInBrowserHeaders(status: number, location: string, nonce: string): string[] { "+
    "if (status === "+redirect.arguments[0].text+") return "+headers(redirect)+"; "+
    "if (status === "+html.arguments[0].text+") return "+headers(html)+"; return "+headers(empty)+"; }");
  return code.join("\n")+"\n";
};
