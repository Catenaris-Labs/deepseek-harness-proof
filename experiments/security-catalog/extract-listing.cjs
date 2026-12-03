// Extract the concrete authorization and fetch objects and the cache guards.
// URL, JS promises and credential stores have separate executable boundaries.
const assert=require("node:assert/strict");
module.exports=function({dsh,decl,call,field,ts,only,manifest,write,data}){
  const src=n=>n.getText(), lit=n=>{assert.ok(ts.isStringLiteral(n));return JSON.stringify(n.text);};
  const route=s=>dsh("llm/llm-deepseek-"+s+"/src/index.ts");
  const proto=s=>dsh("llm/llm-deepseek/src/"+s+".ts");
  for(const name of ["defaults","models","request-pricing","listing-config"])proto(name);
  const cache=proto("listing-cache"),api=proto("listing"),start=decl(cache,"start"),view=decl(cache,"view");
  const host=decl(proto("host"),"createModelListingCache");
  const factory=decl(host,"cache").initializer.arguments[0];
  assert.equal(src(field(factory,"load")),"dependencies.load ?? requestModelListing");
  const url=decl(api,"modelListingURL").body.statements[0].expression.expression;
  assert.equal(src(url.expression),"URL");assert.equal(src(url.arguments[1]),"new URL(baseURL).origin");
  const init=call(decl(api,"requestModelListing"),"fetch").arguments;
  assert.equal(src(init[0]),"url");assert.equal(src(init[1].properties.find(p=>src(p.name)==="signal")),"signal");
  const hdr=field(init[1],"headers").properties;
  assert.equal(src(hdr[0]),"...attributionHeaders()");assert.equal(src(hdr[2]),"...headers");
  assert.deepEqual(init[1].properties.map(p=>src(p.name)),["method","redirect","signal","headers"]);
  assert.equal(src(call(view,"this.dependencies.credential").arguments[0]),"settings.url");
  assert.equal(src(call(start,"this.dependencies.load")),"this.dependencies.load(settings.url, headers, limit.signal)");
  const retScope=decl(view,"scope").initializer;
  assert.equal(src(retScope.whenTrue),"undefined");
  assert.ok(src(retScope.whenFalse).includes("createHash('sha256').update(serializeAuthHeaders(headers)).digest('hex')"));
  assert.equal(src(decl(proto("auth-headers"),"serializeAuthHeaders").body.statements[0].expression),
    "JSON.stringify(Object.entries(headers).sort(([left], [right]) => left.localeCompare(right)))");
  const branches=(node,pattern)=>only(node,x=>ts.isIfStatement(x)&&src(x.expression)===pattern);
  const first=branches(view,"this.settledAt === undefined"), due=first.elseStatement;
  assert.equal(src(first.thenStatement.expression.expression.arguments[0]),"this.start(settings, headers)");
  assert.equal(src(due.thenStatement.expression.expression),"this.start(settings, headers)");
  assert.equal(src(due.expression),"this.dependencies.now() - this.settledAt >= settings.maxAgeMs");
  assert.equal(src(branches(start,"this.inflight !== undefined").thenStatement),"return this.inflight");
  const earlier=decl(start,"generation");assert.equal(src(earlier.initializer),"this.generation");
  const success=call(start,"this.dependencies.load").parent.parent.arguments;
  for(const f of success)assert.equal(src(f.body.statements[0]),"if (generation !== this.generation) return");
  assert.ok(src(success[0]).includes("this.listing = listing"));assert.ok(!/this\.listing\s*=([^=]|$)/.test(src(success[1])));
  const rescope=decl(cache,"rescope").body.statements.map(src);
  for(const expected of ["this.scope = scope","this.listing = undefined","this.settledAt = undefined","this.inflight = undefined",
    "this.failing = false","this.generation += 1"])assert.ok(rescope.includes(expected));
  assert.equal(src(call(decl(cache,"invalidate"),"this.rescope").arguments[0]),"this.scope");
  assert.equal(src(call(decl(cache,"refresh"),"this.view").arguments[0]),"settings");
  const close=decl(cache,"dispose").body.statements.map(src);
  assert.deepEqual(close.slice(0,2),["this.closed = true","this.generation += 1"]);
  assert.ok(src(start).includes("if (this.inflight === run) this.inflight = undefined"));
  assert.ok(src(start).includes("if (generation === this.generation) this.schedule(settings)"));
  assert.ok(src(view).includes("if (scope !== this.scope) this.rescope(scope)"));
  assert.ok(src(view).indexOf("await this.dependencies.credential(settings.url)") < src(view).indexOf("signal?.throwIfAborted()"));
  assert.ok(src(view).includes("if (this.closed) return this.current()"));
  const refresh=decl(cache,"refresh");
  assert.equal(src(decl(refresh,"next").initializer),"this.dependencies.settings()");
  assert.ok(src(refresh).includes("settings = next"));
  assert.ok(src(branches(refresh,"next === undefined").thenStatement).includes("this.invalidate()"));
  const lines=[
    'function catalogPath(): string { return '+lit(url.arguments[0])+'; }',
    'function catalogMethod(): string { return '+lit(field(init[1],"method"))+'; }',
    'function catalogRedirect(): string { return '+lit(field(init[1],"redirect"))+'; }',
    'function catalogDue(age: number, maxAge: number): boolean { return '+src(due.expression).replace("this.dependencies.now() - this.settledAt","age").replace("settings.maxAgeMs","maxAge")+'; }',
  ];
  const identity=dsh("llm/llm/src/attribution.ts");
  const profile=decl(identity,"APP_IDENTITY").initializer;
  const agentHeader=decl(identity,"attributionHeaders").body.statements[0].expression.properties;
  assert.equal(agentHeader.length,1);assert.equal(src(agentHeader[0].initializer),"userAgent(identity)");
  assert.equal(src(decl(identity,"userAgent").body.statements[0].declarationList.declarations[0].initializer),
    "`${identity.product}/${identity.version} (+${identity.url})`");
  assert.equal(src(decl(identity,"userAgent").body.statements[1].expression),
    "identity.suffix === undefined ? base : `${base} ${identity.suffix}`");
  lines.push("function catalogAgentKey(): string { return "+lit(agentHeader[0].name)+"; }",
    "function catalogAgent(): string { return "+lit(field(profile,"product"))+" + '/' + "+JSON.stringify(manifest.version)+
      " + ' (+' + "+lit(field(profile,"url"))+" + ')'; }");
  // Compare the generation values as identities; numeric coercions are not needed.
  lines.push('function catalogObsolete(saved: number, current: number): boolean { return '+
    src(success[0].body.statements[0].expression).replace('this.generation','current').replace('generation','saved')+'; }');
  for(const [name,tree] of [["Key",route("api-key")],["Account",route("account")]]){
    const options=call(decl(tree,"apply"),"createModelListingCache").arguments[3];
    assert.equal(src(field(options,"credential")),name==="Key"?"async url => (await resolveAuth(options(), url))?.headers":
      "async url => (await requestCredential(settings().protocol.baseURL, url))?.headers");
    const req=call(decl(tree,name==="Key"?"resolveAuth":"requestCredential"),"ctx.deepseekAuth.authorize").arguments[0];
    assert.equal(src(field(field(req,"destination"),"url")),"endpoint");
    const source=field(req,"connections").properties[0].initializer;
    assert.ok(src(source).includes(name==="Key"?"baseURL: connection.baseURL, reference: connection.apiKeyEnv":"baseURL"));
    lines.push('function catalog'+name+'Kind(): string { return '+lit(field(req,"billing"))+'; }',
      'function catalog'+name+'Accepts(): string[] { return '+src(field(req,"accepts"))+'; }');
    if(name==="Key")lines.push('function catalogKeyHeaders(): string[] { return '+src(field(req,"apiKeyHeaders"))+'; }');
  }
  const config=dsh("llm/llm-deepseek-api-key/src/config.ts"),acct=dsh("llm/llm-deepseek-account/src/config.ts");
  assert.equal(src(call(decl(config,"resolveAdapterOptions"),"modelListingURL").arguments[0]),"connection.baseURL");
  assert.equal(src(call(decl(acct,"resolveAccountOptions"),"modelListingURL").arguments[0]),"protocol.baseURL");
  const gate=src(decl(config,"listed").initializer);
  lines.push('function catalogKeyEnabled(origin: string, official: string, builtin: boolean): boolean { return '+
    gate.replace("new URL(connection.baseURL).origin","origin").replace("OFFICIAL_ORIGIN","official").replace("isBuiltInCatalog(connection.models)","builtin")+'; }');
  const base=decl(proto("config"),"PUBLIC_BASE_URL").initializer.text;
  assert.equal(src(decl(config,"OFFICIAL_ORIGIN").initializer),"new URL(PUBLIC_BASE_URL).origin");
  lines.push('function catalogDefaultOrigin(): string { return '+JSON.stringify(new URL(base).origin)+'; }');
  write(lines.join("\n")+"\n");
  data('import Lean.Data.Json\nnamespace HarnessSecurity.CatalogData\nopen Lean\n'+
    'def headers (attribution credential : List (String × String)) : Json := Json.mkObj ((attribution ++ [('+
    JSON.stringify(src(hdr[1].name))+','+lit(hdr[1].initializer)+')] ++ credential).map (fun (n,v) => (n,toJson v)))\nend HarnessSecurity.CatalogData\n');
};
