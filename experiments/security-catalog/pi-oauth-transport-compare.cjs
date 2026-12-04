// Exercise the stock grant functions with the pinned fetch and an offline
// dispatcher. All mocked replies and request values are local fixture data.
const assert = require("node:assert/strict");
const {literal, oracle} = require("./oracle.cjs");
const [compiler, pi, out] = process.argv.slice(2);
const undici = require(require("./pi-transport-dependency.cjs")(pi, "undici"));
const {file, declarations, load} = require("./source-fixture.cjs")(compiler, pi);
const tree = file("ai/src/auth/oauth/openai-chatgpt.ts");
const api = load(declarations(tree, [
  "TOKEN_URL", "RESOURCE", "CALLBACK_PORT", "CALLBACK_PATH", "REDIRECT_URI",
  "requestToken", "refreshAccessToken", "exchangeAuthorizationCode",
]), "({refreshAccessToken, exchangeAuthorizationCode})", {fetch: undici.fetch});
const checks = oracle(out, "PiOAuthTransportObservations", "PiOAuthTransport", [
  "open PiOAuthTransport PiOAuth PiRedirect",
  "def issuerOnly (t : Target) := t == endpoint",
  'def row (h : Hop) := #[h.target.origin.protocol,h.target.origin.hostname,h.target.origin.port,h.target.pathQuery,h.verb,toString h.body.isSome,h.body.getD ""]',
]);
const start = new URL("https://auth.openai.com/api/accounts/oauth/token");
const stringTerm = value => "(String.ofList [" +
  Array.from(value.toWellFormed(), c => "Char.ofNat " + c.codePointAt(0)).join(",") + "])";

async function record(flow, values, codes) {
  const previous = undici.getGlobalDispatcher();
  const mock = new undici.MockAgent();
  mock.disableNetConnect();
  undici.setGlobalDispatcher(mock);
  try {
    const rows = [], replies = [];
    mock.get(start.origin).intercept({path: /.*/, method: /.*/}).reply(options => {
      const url = new URL(options.path, options.origin);
      const hasBody = options.body != null;
      rows.push([url.protocol,url.hostname,url.port,url.pathname+url.search,
        options.method,String(hasBody),options.body ?? ""]);
      const status = codes[rows.length - 1];
      if (status === undefined) return {statusCode: 400, data: "fixture complete"};
      const location = "/fixture/hop/" + rows.length + "?step=" + rows.length;
      replies.push("⟨" + status + ",some ⟨endpoint.origin," + literal(location) + "⟩⟩");
      return {statusCode: status, data: "", responseOptions: {headers: {location}}};
    }).persist();
    const signal = new AbortController().signal;
    const [id,secret,verifier] = values;
    const stored = {clientId: id, refresh: secret, access: "previous", scopes: [], expires: 0};
    const codeFlow = flow === "code";
    const pending = codeFlow ? api.exchangeAuthorizationCode(secret, verifier, id, signal) :
      api.refreshAccessToken(stored, signal);
    await assert.rejects(pending, /token request failed \(400\): fixture complete/);
    assert.equal(rows.length, codes.length + 1);
    assert.ok(rows.every(row => typeof row[6] === "string"));
    const req = codeFlow ? "(exchange " + values.map(stringTerm).join(" ") + ")" :
      '((refresh ⟨some ' + stringTerm(id) + ',' + stringTerm(secret) + ',"previous",[],0⟩).getD (exchange "" "" ""))';
    const rs = "[" + replies.join(",") + "]";
    checks.observe("((hops (first " + req + ") piRedirectLimit.toNat " + rs + ").map row).toArray", rows);
    checks.observe("((hops (first " + req + ") piRedirectLimit.toNat " + rs +
      ").map (fun h => row (observe issuerOnly h))).toArray",
      rows.map(row => row[3] === start.pathname ? [...row.slice(0,5),"false",""] : row));
    checks.observe("((destinations endpoint piRedirectLimit.toNat " + rs + ").map Target.pathQuery).toArray",
      rows.filter(row => row[5] === "true").map(row => row[3]));
  } finally {
    undici.setGlobalDispatcher(previous);
    await mock.close();
  }
}

(async () => {
  const characters = [...Array.from({length:128}, (_,i) => String.fromCharCode(i)),
    ...[0x80,0x7ff,0x800,0xd7ff,0xe000,0xffff,0x10000,0x10ffff].map(i => String.fromCodePoint(i))];
  for (const value of characters) {
    const wire = new URLSearchParams([["k",value]]).toString();
    checks.observe("component " + stringTerm(value), wire.slice(2));
  }
  for (const flow of ["code", "refresh"]) {
    for (const values of [["client", "dummy", "verifier"], ["凭据+ id", "a&b=/ 🎈~*", "x\u0000.."],
      ["client", "", ""], ["client", "\ud800", "\udfff"]]) {
      for (const codes of [[], [301], [302], [303], [307], [308], [307,302,308], [308,307,303,301]]) {
        await record(flow, values, codes);
      }
    }
  }
  console.log("Pi OAuth offline transport observations:", checks.write());
})().catch(error => {console.error(error); process.exitCode = 1;});
