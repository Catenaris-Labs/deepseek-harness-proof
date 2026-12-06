// Inspect the implementation that supplies global Fetch in the local Node
// runtime. The generated predicates cover pre-abort, HTTP redirects and string header values.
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
  const bytes=only(src,n=>ts.isBinaryExpression(n) && n.left.getText()==="webidl.converters.ByteString");
  const overflow=only(bytes,n=>ts.isIfStatement(n) && n.expression.getText().includes("charCodeAt(index)"));
  fn("loginByteOverflow","unit: number","boolean",lower(overflow.expression,{"x.charCodeAt(index)":"unit"}));
  const whitespace=decl(src,"isHTTPWhiteSpaceCharCode");
  fn("loginHeaderSpace","code: number","boolean",only(whitespace,ts.isReturnStatement).expression.getText());
  const trim=decl(src,"headerValueNormalize");
  assert.deepEqual(trim.body.statements.filter(ts.isWhileStatement).map(compact),[
    "while(j>i&&isHTTPWhiteSpaceCharCode(potentialValue.charCodeAt(j-1)))--j",
    "while(j>i&&isHTTPWhiteSpaceCharCode(potentialValue.charCodeAt(i)))++i",
  ]);
  assert.equal(compact(only(trim,ts.isReturnStatement).expression),
    "i===0&&j===potentialValue.length?potentialValue:potentialValue.substring(i,j)");
  const valid=only(src,n=>ts.isFunctionDeclaration(n) && n.name?.text==="isValidHeaderValue" &&
    n.parameters[0]?.name.getText()==="potentialValue");
  const ret=only(valid,ts.isReturnStatement).expression;
  assert.equal(ret.operatorToken.kind,ts.SyntaxKind.EqualsEqualsEqualsToken);
  assert.equal(ret.right.kind,ts.SyntaxKind.FalseKeyword);
  const rejected=[];
  function disjunction(n) {
    if(ts.isParenthesizedExpression(n)) return disjunction(n.expression);
    if(ts.isBinaryExpression(n) && n.operatorToken.kind===ts.SyntaxKind.BarBarToken) {
      disjunction(n.left);disjunction(n.right);return;
    }
    rejected.push(n);
  }
  disjunction(ret.left);
  const ends=[],inside=[];
  for(const node of rejected) {
    if(ts.isCallExpression(node)) {
      assert.equal(node.expression.getText(),"potentialValue.includes");
      assert.equal(node.arguments.length,1);assert.equal(node.arguments[0].text.length,1);
      inside.push(node.arguments[0].text.charCodeAt(0));
    } else {
      assert.equal(node.operatorToken.kind,ts.SyntaxKind.EqualsEqualsEqualsToken);
      ends.push([compact(node.left),node.right.text.charCodeAt(0)]);
    }
  }
  assert.deepEqual(ends,[["potentialValue[0]",9],["potentialValue[0]",32],
    ["potentialValue[potentialValue.length-1]",9],["potentialValue[potentialValue.length-1]",32]]);
  fn("loginHeaderForbidden","unit: number","boolean",inside.map(v=>"unit === "+v).join(" || "));
  const append=decl(src,"appendHeader");
  assert.equal(compact(append.body.statements[0]),"value=headerValueNormalize(value)");
  assert.ok(call(append,"isValidHeaderValue").end < call(append,"getHeadersList(headers).append").pos);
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
