// Stop at fetch entry so no OAuth server, token, or network access is needed.
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const {file, declarations, load} = require("./source-fixture.cjs")(compiler, pi);
const {literal, oracle} = require("./oracle.cjs");
const tree = file("ai/src/auth/oauth/openai-chatgpt.ts");
const check = oracle(out, "PiOAuthObservations", "PiOAuth", ["open PiOAuth"]);
const names = ["TOKEN_URL","RESOURCE","CALLBACK_PORT","CALLBACK_PATH","REDIRECT_URI",
  "requestToken","refreshAccessToken","exchangeAuthorizationCode"];
const stop = Symbol("observed fetch");

function leanString(s) {
  return "(String.ofList [" + Array.from(s,c=>"Char.ofNat "+c.codePointAt(0)).join(",") + "])";
}

async function sample(flow, id, secret, verifier, oldAccess) {
  const signal = new AbortController().signal;
  let seen;
  async function fetch(endpoint, options) {
    assert.equal(seen, undefined);
    assert.deepEqual(Object.keys(options), ["method","headers","body","signal"]);
    assert.equal(options.signal, signal);
    assert.ok(options.body instanceof URLSearchParams);
    seen = {endpoint, verb:options.method, headers:Object.entries(options.headers).flat(),
      form:Array.from(options.body.entries()).flat()};
    throw stop;
  }
  const api = load(declarations(tree,names), "({refreshAccessToken,exchangeAuthorizationCode})", {fetch});
  const stored = {clientId:id,refresh:secret,access:oldAccess,scopes:["other"],expires:123};
  try {
    if (flow === "code") await api.exchangeAuthorizationCode(secret,verifier,id,signal);
    else await api.refreshAccessToken(stored,signal);
    assert.fail("Expected fixture to terminate at fetch or validation");
  } catch (error) {
    if (error !== stop) assert.match(String(error), /does not contain an issued client ID/);
  }
  const client = typeof id === "string" ? "(some "+leanString(id)+")" : "none";
  const term = flow === "code" ? "(some (exchange "+[id,secret,verifier].map(leanString).join(" ")+"))"
    : "(refresh ⟨"+client+","+leanString(secret)+","+leanString(oldAccess)+',["other"],123⟩)';
  if (!seen) return check.observe(term+".isNone",true);
  const array = xs => "#["+xs.map(leanString).join(",")+"]";
  const expected = "(⟨"+literal(seen.endpoint)+","+literal(seen.verb)+","+array(seen.headers)+","+array(seen.form)+",none⟩ : Outbound)";
  check.observe(term+" == some "+expected,true);
}

(async () => {
  for (const id of [undefined, null, 9, "", " \t", "\u00a0\ufeff", "\u2001", "\u2029",
      "\u0085", "\u200b", " c ", "issued-client", "凭据客户端"]) {
    for (const oldAccess of ["previous-one","previous-two"])
      await sample("refresh",id,"fixture + / & =", "",oldAccess);
  }
  for (const id of ["client", "", "客户端"]) {
    for (const verifier of ["fixture-verifier", "a + b & c"])
      await sample("code",id,"fixture-code",verifier,"");
  }
  console.log("Recorded "+check.write()+" initial OAuth requests or preflight refusals from Pi.");
})().catch(error=>{console.error(error);process.exitCode=1;});
