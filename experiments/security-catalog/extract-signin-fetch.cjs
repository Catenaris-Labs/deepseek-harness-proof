// Inspect the implementation that supplies global Fetch in the local Node
// runtime. The generated predicates cover pre-abort and HTTP redirects only.
const assert=require("node:assert/strict");
module.exports=function extract({ts,only,decl,call,lower,fn}) {
  const js=process.binding("natives")["internal/deps/undici/undici"];
  assert.equal(typeof js,"string","built-in Undici source is required for the Node Fetch projection");
  const src=ts.createSourceFile("builtin.js",js,ts.ScriptTarget.Latest,true,ts.ScriptKind.JS);
  const compact=n=>n.getText().replace(/\s+/g,"").replace(/;(?=}|$)/g,"").replaceAll("'",'"');
  const copySignal=only(src,n=>ts.isIfStatement(n) && compact(n.expression)==="signal.aborted" &&
    compact(n.thenStatement)==="{ac.abort(signal.reason)}" && ts.isConstructorDeclaration(n.parent.parent.parent.parent));
  const constructor=copySignal.parent.parent.parent.parent;
  const source=only(constructor,n=>ts.isIfStatement(n) && compact(n.thenStatement)==="{signal=init.signal}");
  assert.ok(source.end<copySignal.pos);
  assert.ok(compact(constructor).includes("this.#signal=ac.signal;"));
  const getter=only(constructor.parent,n=>ts.isGetAccessorDeclaration(n) && n.name.getText()==="signal");
  assert.equal(compact(only(getter,ts.isReturnStatement).expression),"this.#signal");
  const early=only(src,n=>ts.isIfStatement(n) && compact(n.expression)==="requestObject.signal.aborted" &&
    n.thenStatement.getText().includes("abortFetch("));
  const impl=early.parent.parent, fetching=call(impl,"fetching");
  assert.ok(ts.isFunctionDeclaration(impl) && early.end<fetching.pos);
  assert.deepEqual(early.thenStatement.statements.map(compact).map(s=>s.replace(/,null\)$/u,")")),
    ["abortFetch(p,request,null,requestObject.signal.reason)","returnp.promise"]);
  assert.equal(compact(call(impl,"getRequestDispatcher").arguments[0]),"requestObject");
  assert.ok(call(impl,"getRequestDispatcher").pos>=fetching.pos);
  fn("loginPreAborted","aborted: boolean","boolean",lower(early.expression,{"requestObject.signal.aborted":"aborted"}));
  const http=decl(src,"httpFetch");
  const group=only(http,n=>ts.isIfStatement(n) && compact(n.expression)==="redirectStatusSet.has(actualResponse.status)");
  const mode=only(group,n=>ts.isIfStatement(n) && compact(n.expression)==='request.redirect==="error"');
  assert.equal(compact(mode.thenStatement),'{response=makeNetworkError("unexpectedredirect")}');
  assert.equal(compact(mode.elseStatement.expression),'request.redirect==="manual"');
  const follow=mode.elseStatement.elseStatement;
  assert.equal(compact(follow.expression),'request.redirect==="follow"');
  assert.equal(compact(follow.thenStatement),"{response=awaithttpRedirectFetch(fetchParams,response)}");
  const redirect=call(http,"httpRedirectFetch");
  assert.ok(follow.thenStatement.pos<=redirect.pos && redirect.end<=follow.thenStatement.end);
  assert.equal(compact(decl(src,"redirectStatusSet").initializer),"newSet(redirectStatus)");
  const codes=only(decl(src,"redirectStatus").initializer,ts.isArrayLiteralExpression).elements;
  assert.ok(codes.every(ts.isNumericLiteral));
  fn("loginHttpRedirect","status: number","boolean",codes.map(n=>"status === "+n.text).join(" || "));
  fn("loginFollow","mode: string","boolean",lower(follow.expression,{"request.redirect":"mode"}));
};
