const assert=require("node:assert/strict");
module.exports=({pi,sdk,undici,ts,decl,only,write})=>{
  const compact=n=>n.getText().replace(/\s+/g,"");
  const has=(node,...pieces)=>{for(const p of pieces)assert.ok(compact(node).includes(p),p);};
  has(pi("coding-agent/src/main.ts"),"configureHttpDispatcher()");
  has(decl(pi("coding-agent/src/core/http-dispatcher.ts"),"configureHttpDispatcher"),
    "globalThis.fetch===originalGlobalFetch","undici.install?.()","installedGlobalFetch=globalThis.fetch");
  has(undici("index.js"),"globalThis.fetch=module.exports.fetch","module.exports.install=install");
  has(decl(sdk("internal/shims.ts"),"getDefaultFetch"),"returnfetch");
  const constants=undici("lib/web/fetch/constants.js");
  const statuses=only(decl(constants,"redirectStatus"),ts.isArrayLiteralExpression).elements.map(n=>Number(n.text));
  const impl=undici("lib/web/fetch/index.js"), redirect=decl(impl,"httpRedirectFetch");
  assert.deepEqual(decl(impl,"GET_OR_HEAD").initializer.elements.map(n=>n.text),["GET","HEAD"]);
  has(decl(impl,"httpFetch"),"redirectStatusSet.has(actualResponse.status)","request.redirect==='follow'","awaithttpRedirectFetch(fetchParams,response)");
  has(redirect,"responseLocationURL(actualResponse,requestCurrentURL(request).hash)","!urlIsHttpHttpsScheme(locationURL)",
    "request.redirectCount+=1","request.urlList.push(locationURL)","returnmainFetch(fetchParams,true)");
  const extraction=decl(undici("lib/web/fetch/body.js"),"extractBody");
  const form=only(extraction,n=>ts.isIfStatement(n)&&compact(n.expression)==="webidl.is.URLSearchParams(object)");
  assert.deepEqual(form.thenStatement.statements.map(compact),["source=object.toString()","type='application/x-www-form-urlencoded;charset=UTF-8'"]);
  has(redirect,"request.body=safelyExtractBody(request.body.source)[0]");
  const limit=only(redirect,n=>ts.isBinaryExpression(n)&&n.left.getText()==="request.redirectCount"&&n.operatorToken.kind===ts.SyntaxKind.EqualsEqualsEqualsToken).right.text;
  const rewrite=only(redirect,n=>ts.isIfStatement(n)&&compact(n.thenStatement).includes("request.method='GET'"));
  has(rewrite.thenStatement,"request.body=null","request.headersList.delete(headerName)");
  const drop=only(redirect,n=>ts.isIfStatement(n)&&compact(n.expression)==="!sameOrigin(requestCurrentURL(request),locationURL)");
  has(drop.thenStatement,"request.headersList.delete('authorization',true)");
  const origin=decl(undici("lib/web/fetch/util.js"),"sameOrigin");
  const same=only(origin,n=>ts.isIfStatement(n)&&compact(n.expression).startsWith("A.protocol==="));
  assert.equal(compact(same.expression),"A.protocol===B.protocol&&A.hostname===B.hostname&&A.port===B.port");
  const condition=compact(rewrite.expression);
  assert.equal(condition,"([301,302].includes(actualResponse.status)&&request.method==='POST')||(actualResponse.status===303&&!GET_OR_HEAD.includes(request.method))");
  write(["function piRedirectLimit(): number { return "+limit+"; }",
    "function piRedirectStatus(s: number): boolean {return "+statuses.map(s=>"s === "+s).join(" || ")+";}",
    "function piRedirectGet(s: number, verb: string): boolean {return ((s === 301 || s === 302) && verb === 'POST') || (s === 303 && verb !== 'GET' && verb !== 'HEAD');}"].join("\n")+"\n");
};
