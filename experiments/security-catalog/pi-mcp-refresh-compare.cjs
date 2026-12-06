// Execute one real refresh attempt, including tokenRequest, parser, provider and file store.
// The caller supplies an isolated agent directory. Fetch returns a synthetic HTTP reply.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = async function compare({file, functions, klass, store, filename, server, key, legacy, out, val, stateTerm}) {
  const flow = file("mcp/src/oauth/flow.ts");
  const {isObject} = functions(file("mcp/src/protocol/jsonrpc.ts"), ["isObject"]);
  const parser = functions(file("mcp/src/oauth/types.ts"),
    ["object","compact","absent","requiredString","optionalString","parseOAuthTokens"], {isObject});
  const errors = functions(file("mcp/src/oauth/errors.ts"), ["OAuthError","OAuthInsecureEndpointError"]);
  const {selectResource} = functions(file("mcp/src/oauth/discovery.ts"), ["resourceUrlFromServerUrl","selectResource"]);
  const {runFlow} = functions(flow, ["loopback","secureEndpoint","selectClientAuthMethod","applyClientAuthentication",
    "tokenRequest","refreshAuthorization","withScope","runFlow"], {...errors,...parser,isObject,selectResource});
  const clock = 123456;
  const Provider = klass(file("mcp/src/oauth/provider.ts"), "McpOAuthProvider", {Date:{now:()=>clock}});
  const href = new URL(server[1]).href;
  const lines = ["import PiMcpRefresh","open HarnessSecurity.PiMcpRefresh HarnessSecurity.PiMcpOAuthStore HarnessSecurity.PiBody"];
  const guards = [];
  function decimal(n) {
    const [digits, exponent] = n.toExponential().split("e");
    const coefficient = BigInt(digits.replace(".",""));
    const scale = (digits.split(".")[1]?.length ?? 0) - Number(exponent);
    return "(⟨" + (coefficient * 10n ** BigInt(Math.max(0,-scale))) + "," + Math.max(0,scale) + "⟩ : Lean.JsonNumber)";
  }
  function fileValue(value) {
    if (typeof value === "number") return "(.num " + decimal(value) + ")";
    if (value && !Array.isArray(value) && typeof value === "object") {
      return "(.obj [" + Object.entries(value).map(([k,v]) => "(" + JSON.stringify(k) + "," + fileValue(v) + ")").join(",") + "])";
    }
    return val(value);
  }
  const token = {access_token:"new-access",token_type:"bearer"};
  const cases = [{json:token}, {json:{...token,error:""}}, {raw:"invalid JSON"}, {json:[]}, {json:null}];
  for (const field of ["access_token","token_type","refresh_token","scope","id_token","expires_in"]) {
    for (const v of [null,""," ",false,0,1.5,"2",{},[],["4"]]) cases.push({json:{...token,[field]:v}});
  }
  for (const expiry of [-1000.25,"Infinity","1e500","-1e305"]) cases.push({json:{...token,expires_in:expiry}});
  for (const status of [200,201,400,401,500]) {
    for (const error of [undefined,"invalid_grant","server_error",17]) cases.push({status,json:{...token,error}});
  }
  for (const location of ["named","legacy","foreign","empty"]) {
    for (const oldScope of [undefined,"","read"]) {
      for (const reply of [token,{...token,scope:"write",refresh_token:"rotated",expires_in:0,id_token:"id",extra:"discard"}]) {
        cases.push({location,oldScope,json:reply});
      }
    }
  }
  for (const [index,test] of cases.entries()) {
    const grant = {access_token:"old-access",refresh_token:"old-refresh",token_type:"bearer",scope:test.oldScope};
    const prior = {serverUrl:href,tokens:grant,tokensExpireAt:42,codeVerifier:"pending",oauthState:"pending-state",
      clientInformation:{client_id:"client"},discovery:{authorizationServerUrl:"https://issuer.invalid",
        authorizationServerMetadata:{token_endpoint:"https://issuer.invalid/token"}}};
    const other = {preserved:"unrelated"};
    fs.writeFileSync(filename, JSON.stringify({[key]:prior, other}));
    const handle = store.forServer(...server);
    const provider = new Provider({serverUrl:href,redirectUrl:"http://localhost/cb",clientMetadata:{},store:handle});
    const originalSave = provider.saveTokens.bind(provider);
    let saves = 0;
    provider.saveTokens = async tokens => { saves++; return originalSave(tokens); };
    let calls = 0, snapshot;
    const status = test.status ?? 200;
    const raw = test.raw ?? JSON.stringify(test.json);
    const fetch = async (url, init) => {
      assert.equal(++calls,1);
      assert.equal(url.href,"https://issuer.invalid/token");
      assert.equal(init.method,"POST");
      assert.equal(init.body.get("refresh_token"),grant.refresh_token);
      if (test.location === "foreign") handle.save({...prior,serverUrl:"https://other.invalid",privateField:"foreign"});
      if (test.location === "legacy") fs.writeFileSync(filename, JSON.stringify({[legacy]:prior, other}));
      if (test.location === "empty") fs.writeFileSync(filename, JSON.stringify({other}));
      snapshot = JSON.parse(fs.readFileSync(filename,"utf8"));
      return new Response(raw,{status});
    };
    let outcome;
    try { outcome = await runFlow(provider,{serverUrl:href,fetch,refreshOnly:true}); }
    catch (err) { assert.ok(err instanceof errors.OAuthError); outcome = "error"; }
    assert.equal(calls,1);
    assert.equal(saves,outcome === "AUTHORIZED" ? 1 : 0);
    const final = JSON.parse(fs.readFileSync(filename,"utf8"));
    assert.ok(Object.keys(final).every(k => [key,legacy,"other"].includes(k)));
    if (!saves) assert.deepEqual(final,snapshot);
    let body;
    try { body = JSON.parse(raw); } catch {}
    const numeric = Number(body?.expires_in);
    const number = Number.isFinite(numeric) && typeof body?.expires_in !== "number"
      ? "(fun _ => some " + decimal(numeric) + ")" : "(fun _ => none)";
    const deadline = "(expireAt (Float.ofInt " + clock + "))";
    const scope = test.oldScope === undefined ? "none" : "(some " + JSON.stringify(test.oldScope) + ")";
    const name = "r" + index;
    lines.push("private def " + name + " := saved " + number + " " + deadline + " " + JSON.stringify(href) +
      " (keys " + JSON.stringify(server[0]) + " " + JSON.stringify(href) + ") " + stateTerm(snapshot) +
      ' "old-refresh" ' + scope + " " + (status>=200 && status<300) + " " + val(body));
    guards.push("#guard " + name + ".isSome == " + Boolean(saves));
    if (saves) {
      for (const q of [key,legacy,"other"]) {
        guards.push("#guard (" + name + ".map (fun d => (present (d " + JSON.stringify(q) + "), (d " +
          JSON.stringify(q) + ").json))) == some (" + Object.hasOwn(final,q) + ", (" + fileValue(final[q]) + " : Value).json)");
      }
    }
  }
  const {authorizeMcp} = functions(flow, ["authorizeMcp"], {runFlow,...errors});
  const settings = functions(file("mcp/src/oauth/client-settings.ts"),
    ["CALLBACK_HOST","CALLBACK_PATH","DEFAULT_REDIRECT_URL","OAUTH_REQUEST_TIMEOUT_MS","timedFetch",
     "offersClientMetadataDocument","loopbackSettings","registeredRedirectUrls","createOAuthClientProvider"],
    {McpOAuthProvider:Provider});
  const auth = file("mcp/src/oauth/auth-provider.ts");
  const {refreshStoredTokens} = functions(auth, ["refreshStoredTokens"], {...settings,authorizeMcp});
  for (const mode of ["same","rotate-refresh-only","rotate-access"]) {
    const before = {serverUrl:href,tokensExpireAt:clock,tokens:{access_token:"old-access",refresh_token:"old-refresh"},
      clientInformation:{client_id:"client"},discovery:{authorizationServerUrl:"https://issuer.invalid",
        authorizationServerMetadata:{token_endpoint:"https://issuer.invalid/token"}}};
    const first = {[key]:before};
    fs.writeFileSync(filename,JSON.stringify(first));
    const handle = store.forServer(...server);
    let submitted, locks = 0;
    const fetch = async (url,init) => {
      assert.equal(url.href,"https://issuer.invalid/token");
      assert.equal(submitted,undefined);
      submitted = init.body.get("refresh_token");
      return Response.json(token);
    };
    const {createMcpAuthProvider} = functions(auth, ["REFRESH_SKEW_MS","createMcpAuthProvider"],
      {refreshStoredTokens,Date:{now:()=>clock},globalThis:{fetch}});
    const client = createMcpAuthProvider({serverUrl:href,clientName:"Pi",settings:()=>({}),store:{
      ...handle,withRefreshLock:fn=>handle.withRefreshLock(async()=>{
        locks++;
        if (mode==="rotate-refresh-only") handle.save({...before,tokens:{...before.tokens,refresh_token:"later-refresh"}});
        if (mode==="rotate-access") handle.save({...before,tokens:{...before.tokens,access_token:"later-access"}});
        return fn();
      })
    }});
    const used = await client.token();
    await client.settled();
    const after = JSON.parse(fs.readFileSync(filename));
    assert.equal(locks,1);
    assert.equal(submitted,mode==="same" ? "old-refresh" : mode==="rotate-refresh-only" ? "later-refresh" : undefined);
    const keyTerm = "(keys "+JSON.stringify(server[0])+" "+JSON.stringify(href)+")";
    guards.push("#guard (access "+keyTerm+" (fun _ => 0) (Float.ofInt "+clock+") (some "+stateTerm(first)+
      ") (some "+stateTerm(after)+")).json == ("+val(used)+" : Value).json");
    if (submitted !== undefined) {
      const projection = "(do let issued ← admit (fun _ => none) true "+val(token)+
        "; return (rotation issued "+JSON.stringify(submitted)+" none).fields.json : Option Lean.Json)";
      guards.push("#guard "+projection+" == some ("+val(after[key].tokens)+" : Value).json");
      assert.equal(used,token.access_token);
    } else {
      assert.equal(used,"later-access");
    }
  }
  await require("./pi-mcp-recovery-compare.cjs")({file,functions,parser,errors,isObject,selectResource,Provider,
    store,filename,server,key,legacy,out,val,stateTerm});
  fs.writeFileSync(path.join(out,"PiMcpRefreshObservations.lean"), [...lines,...guards].join("\n")+"\n");
  console.log(cases.length + " refresh response cases; 3 full provider connections; " + guards.length + " Lean comparisons");
};
