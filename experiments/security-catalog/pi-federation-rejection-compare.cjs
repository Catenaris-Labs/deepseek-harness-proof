const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const path = require("node:path");
const [compiler, pi, out] = process.argv.slice(2);
const sdk = require("./pi-transport-dependency.cjs")(pi, "@anthropic-ai/sdk");
const clientFixture = require("./pi-federation-client-fixture.cjs");
const {file, load, declarations} = require("./source-fixture.cjs")(compiler, pi);
const {oracle, literal} = require("./oracle.cjs");
const api = file("ai/src/api/anthropic-messages.ts");
const retrySource = file("ai/src/utils/provider-retry.ts");
const retryNames = ["DEFAULT_MAX_RETRY_DELAY_MS", "createAbortError", "isProviderError",
  "isRetryableProviderError", "validateServerRetryDelayMs", "getRetryDelayMs", "abortableSleep",
  "retryProviderRequest"];
const retry = load(declarations(retrySource, retryNames), "retryProviderRequest", {
  headersToRecord: load(declarations(file("ai/src/utils/headers.ts"), ["headersToRecord"]), "headersToRecord")
});
const body = {model: "fixture", max_tokens: 1, messages: [{role: "user", content: "public"}]};
const defs = ["open FederationTokenCache FederationRejection",
  // The fixture endpoint returns the refresh ticket number as the token.
  "private def readFixture (s : State) : String × State × Array Bool := Id.run do",
  "  let a := get s (some 3500) 50",
  "  match a.started with",
  "  | some (n,force) =>",
  "    let finish := Event.settle n (some (toString n))",
  '    return ((bearerAfter a [finish] []).getD "missing header",step a.nextState finish,#[force])',
  "  | none => match a.answer with",
  '    | .ready _ => return ((bearerAfter a [] []).getD "missing header",a.nextState,#[])',
  '    | .waitFor _ => return ("unexpected pending",a.nextState,#[])',
  "private def fixtureTrace (s : State) : List Failure → Array String × Array Bool × State",
  "  | [] => let (v,t,flags) := readFixture s; (#[v],flags,t)",
  "  | f::rest => let (v,t,flags) := readFixture s",
  "               let (vs,fs,final) := fixtureTrace (afterHttp t f true true false) rest",
  "               (#[v] ++ vs,flags ++ fs,final)"];
const check = oracle(out, "FederationRejectionObservations", "FederationRejection", defs);
const response = (obj, status = 200, headers = {}) => new Response(JSON.stringify(obj), {
  status, headers: {"content-type": "application/json", ...headers}
});
function bindSend(client, model, options) {
  return load(declarations(api, ["requestOptions", "send"]), "send", {
    client, model, options, retryProviderRequest: retry
  });
}

const model = {provider: "anthropic", baseUrl: "https://api.anthropic.com"};
function clones(fileName, fetch) {
  const config = {organization_id: "org", authentication: {type: "oidc_federation",
    federation_rule_id: "rule", identity_token: {source: "file", path: fileName}}};
  const build = clientFixture(compiler, pi, sdk);
  return workspace => build(model, undefined, undefined, fetch, undefined, undefined,
    {...config, workspace_id: workspace}).client;
}

async function scenario(dir, name, budget, failures) {
  const fileName = path.join(dir, name);
  await fs.writeFile(fileName, "assertion-" + name);
  const wire = [], forces = [], observedErrors = [], sdkCounts = [];
  let seq = 0, at = 0, nextCall = false;
  const fetch = async (url, init) => {
    const pathname = new URL(url).pathname;
    if (pathname === "/v1/oauth/token") {
      assert.equal(JSON.parse(init.body).assertion, "assertion-" + name);
      return response({access_token: String(seq++), token_type: "Bearer", expires_in: 3600});
    }
    assert.equal(pathname, "/v1/messages");
    const headers = new Headers(init.headers);
    wire.push(headers.get("authorization"));
    sdkCounts.push(headers.get("x-stainless-retry-count"));
    if (nextCall) return response({type: "message", content: []});
    assert.ok(at < failures.length, "unplanned extra Messages attempt");
    const [status, hint] = failures[at++];
    const h = {"retry-after-ms": "1"};
    if (hint !== "") h["x-should-retry"] = hint;
    return response({type:"error", error:{type:"api_error",message:"fixture"}}, status, h);
  };
  const clone = clones(fileName, fetch);
  const client = clone(), cache = client._authState.tokenCache;
  const provide = cache.provider.bind(cache);
  cache.provider = opts => { forces.push(opts?.forceRefresh === true); return provide(opts); };
  const send = bindSend(client, model, {maxRetries: budget, onResponse: x => observedErrors.push(x.status)});
  await assert.rejects(() => send(body), e => e.status === observedErrors.at(-1));
  nextCall = true;
  await bindSend(clone(), model, {})(body);
  const fsName = name + "Failures", seen = name + "Seen", trace = name + "Trace";
  defs.push("private def " + fsName + " : List Failure := [" +
    failures.map(([status,hint]) => "⟨" + status + "," + literal(hint) + "⟩").join(",") + "]");
  defs.push("private def " + seen + " := observed " + (budget ?? 0) + " " + fsName);
  defs.push("private def " + trace + " := fixtureTrace {} " + seen);
  check.observe("(" + seen + ".map Failure.status).toArray", observedErrors);
  check.observe(trace + ".1", wire);
  check.observe(trace + ".2.1", forces);
  check.observe(trace + '.1.map (fun _ => toString Pure.fcSdkBudget)', sdkCounts);
  check.observe(trace + ".2.2.cached.getD \"\"", cache.cached.token);
}

// A late failure belongs to the SDK auth state which sent the request. Its
// response can arrive after a different clone has already refreshed it.
async function overlap(dir) {
  const fileName = path.join(dir, "overlap");
  await fs.writeFile(fileName, "fixture");
  const seen = [], entered = Promise.withResolvers(), release = Promise.withResolvers();
  let mint = 0;
  const reject = () => response({type:"error", error:{type:"api_error",message:"fixture"}},401);
  const clone = clones(fileName, async (url, init) => {
    if (new URL(url).pathname === "/v1/oauth/token") {
      assert.equal(JSON.parse(init.body).assertion, "fixture");
      return response({access_token: String(mint++), token_type:"Bearer", expires_in:3600});
    }
    assert.equal(new URL(url).pathname,"/v1/messages");
    seen.push(new Headers(init.headers).get("authorization"));
    if (seen.length === 1) { entered.resolve(); await release.promise; return reject(); }
    if (seen.length === 2) return reject();
    return response({type:"message", content:[]});
  });
  const send = () => bindSend(clone(),model,{})(body);
  const first = assert.rejects(send, e => e.status === 401);
  await Promise.race([entered.promise, first.then(() => { throw Error("first request ended before dispatch"); })]);
  try {
    await assert.rejects(send, e => e.status === 401);
    await send();
    check.observe("overNew.2.1.cached.getD \"\"", clone()._authState.tokenCache.cached.token);
  } finally {
    release.resolve();
    await first;
  }
  check.observe("overLate.forced",clone()._authState.tokenCache.nextForce);
  await send();
  defs.push("private def overA := readFixture {}",
    "private def overB := readFixture overA.2.1",
    'private def overNew := readFixture (afterHttp overB.2.1 ⟨401,""⟩ true true false)',
    'private def overLate := afterHttp overNew.2.1 ⟨401,""⟩ true true false',
    "private def overEnd := readFixture overLate");
  check.observe('#[overA.1, overB.1, overNew.1, overEnd.1]',seen);
  check.observe('overEnd.2.1.next',mint);
}

async function switched(dir) {
  const fileName = path.join(dir,"switch");
  await fs.writeFile(fileName,"fixture");
  const entered = Promise.withResolvers(), release = Promise.withResolvers();
  const wire = [], exchange = [];
  const clone = clones(fileName, async (url,init) => {
    if (new URL(url).pathname === "/v1/oauth/token") {
      const fields = JSON.parse(init.body);
      exchange.push(fields.workspace_id);
      return response({access_token: String(exchange.length-1),token_type:"Bearer",expires_in:3600});
    }
    assert.equal(new URL(url).pathname,"/v1/messages");
    wire.push(new Headers(init.headers).get("authorization"));
    if (wire.length === 1) {
      entered.resolve();
      await release.promise;
      return response({type:"error",error:{type:"api_error",message:"fixture"}},401);
    }
    return response({type:"message",content:[]});
  });
  const a = clone("a"), pending = assert.rejects(() => bindSend(a,model,{})(body),e => e.status === 401);
  await Promise.race([entered.promise, pending.then(() => { throw Error("missing dispatch"); })]);
  let b;
  try {
    b = clone("b");
    await bindSend(b,model,{})(body);
  } finally {
    release.resolve();
    await pending;
  }
  await bindSend(clone("b"),model,{})(body);
  defs.push('private def reqA : FederationClient.Request := ⟨"base",⟨"r","o","f",none,some "a"⟩,none⟩',
    'private def reqB := { reqA with config := { reqA.config with workspace := some "b" } }',
    'private def oldClone := FederationClient.acquire none reqA',
    'private def replacedBy := FederationClient.acquire (some oldClone) reqB',
    'private def beforeLate : Table := fun i => { cached := some (toString (i-1)) }',
    'private def afterLate := deliver beforeLate oldClone ⟨401,""⟩');
  check.observe("(afterLate oldClone.generation).forced",a._authState.tokenCache.nextForce);
  check.observe("(afterLate replacedBy.generation).forced",b._authState.tokenCache.nextForce);
  check.observe('#["Bearer 0", "Bearer 1", (readFixture (afterLate replacedBy.generation)).1]',wire);
  check.observe('#[oldClone.owner.config.workspace.getD "",replacedBy.owner.config.workspace.getD ""]',exchange);
}

// Exercise the pinned Fetch redirect implementation on the real reissued
// SDK POST. Mock only the dispatcher's HTTP replies and the token issuer.
async function redirected(dir) {
  const fileName = path.join(dir,"redirect");
  await fs.writeFile(fileName,"fixture");
  const u = require(require("./pi-transport-dependency.cjs")(pi,"undici"));
  const mock = new u.MockAgent();
  const previous = u.getGlobalDispatcher();
  mock.disableNetConnect();
  u.setGlobalDispatcher(mock);
  const from = model.baseUrl, other = "https://other.invalid";
  const redirects = [[307,from + "/again"],[302,other + "/done"],[308,from + "/return"]];
  const wire = [];
  let mint = 0, index = 0;
  const target = url => "⟨⟨" + [url.protocol,url.hostname,url.port].map(literal).join(",") + "⟩," +
    literal(url.pathname + url.search) + "⟩";
  try {
    for (const origin of [from,other]) {
      mock.get(origin).intercept({path:/.*/,method:/.*/}).reply(req => {
        const url = new URL(req.path, req.origin);
        const json = (statusCode,obj) => ({statusCode,data:JSON.stringify(obj),
          responseOptions:{headers:{"content-type":"application/json"}}});
        if (url.pathname === "/v1/oauth/token") {
          assert.equal(url.origin,from);
          assert.equal(JSON.parse(req.body).assertion,"fixture");
          return json(200,{access_token:String(mint++), token_type:"Bearer", expires_in:3600});
        }
        if (index++ === 0) return json(401,{type:"error",error:{type:"api_error", message:"fixture"}});
        const h = new Headers(req.headers);
        wire.push([url.origin,url.pathname + url.search,req.method,h.get("authorization") ?? "",req.body ?? ""]);
        const hop = redirects[wire.length-1];
        return hop ? {statusCode:hop[0],data:"",responseOptions:{headers:{location:hop[1]}}}
          : json(200,{type:"message",content:[]});
      }).persist();
    }
    const clone = clones(fileName,u.fetch);
    await assert.rejects(() => bindSend(clone(),model,{})(body),e => e.status === 401);
    await bindSend(clone(),model,{})(body);
    assert.equal(mint,2);
    // Replay just the successful forced read, with its own completion.
    defs.push('private def redState := afterHttp (readFixture {}).2.1 ⟨401,""⟩ true true false',
      "private def redAction := get redState (some 3500) 50",
      'private def redHeader := bearerAfter redAction [.settle redState.next (some "1")] []',
      "private def redReplies : List PiRedirect.Reply := [" + redirects.map(([status,dst]) =>
        "⟨" + status + ",some " + target(new URL(dst)) + "⟩").join(",") + "]",
      "private def redWire := sends PiFederation.endpoint.origin " + literal(wire[0][4]) + " redHeader redReplies");
    check.observe('(redWire.map (fun h => #[h.target.origin.protocol ++ "//" ++ h.target.origin.hostname,' +
      'h.target.pathQuery,h.verb,h.auth.getD "",h.body.getD ""])).toArray',wire);
  } finally {
    u.setGlobalDispatcher(previous);
    await mock.close();
  }
}

(async () => {
  for (const k of Object.keys(process.env)) if (k.startsWith("ANTHROPIC_")) delete process.env[k];
  const dir = await fs.mkdtemp(path.join(path.resolve(out),"pi-http-"));
  try {
    await scenario(dir, "ordinary", 2, [[401,""],[401,"true"],[403,""]]);
    await scenario(dir, "zero", undefined, [[401,"true"]]);
    await scenario(dir, "repeated", 2, [[401,"true"],[401,"true"],[401,"true"]]);
    await scenario(dir, "mixed", 3, [[429,""],[401,"true"],[500,"false"],[409,""]]);
    await scenario(dir, "header", 2, [[403,"true"],[401,"TRUE"],[401,"true"]]);
    await overlap(dir);
    await switched(dir);
    await redirected(dir);
    console.log("Pi federation HTTP rejection observations:", check.write());
  } finally {
    await fs.rm(dir, {recursive:true, force:true});
  }
})().catch(e => { console.error(e); process.exitCode = 1; });
