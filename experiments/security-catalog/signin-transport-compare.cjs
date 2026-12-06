// Record calls made by DSH's own platformRequest. The network peer is offline.
const assert = require("node:assert/strict");
const crypto = require("node:crypto");
const {oracle,literal:L} = require("./oracle.cjs");
const origin = "http://localhost:4321";
const strings = values => "["+values.map(L).join(",")+"]";
module.exports = function transport(out) {
  const proof = oracle(out,"SignInTransportObservations","SignInTransport",[
    "open HarnessSecurity.SignInTransport",
    'private def replyTag : SignInTransport.Reply → String | .delegate => "next" | .bad => "400" | .stale => "410" | .accept c => "accept:" ++ c',
    "private def wire (r : Request) := #[r.url,r.verb,r.redirect] ++ r.fields",
  ]);
  function fixture(locale,source,deviceId) {
    const verifier = Buffer.alloc(32,1).toString("base64url");
    const state = Buffer.alloc(32,2).toString("base64url");
    const challenge = crypto.createHash("sha256").update(verifier).digest("base64url");
    const listener = "(⟨"+[origin+"/",origin,state].map(L).join(",")+"⟩ : Listener)";
    const a = "(⟨"+listener+","+[challenge,verifier,locale,source,deviceId,"fixture-cpu","version"].map(L).join(",")+"⟩ : Attempt)";
    const history = [];
    function received(req,phase,occupied,aborted,actual) {
      let host, url;
      try {host=new URL("http://"+(req.headers.host??"")).href;} catch {}
      try {url=new URL(req.url??"/",origin);} catch {}
      const cb = "⟨"+[host?"some "+L(host):"none",url?"some ("+L(url.origin)+","+L(url.pathname)+")":"none",L(req.method),
        strings(url?.searchParams.getAll("state")??[]),strings(url?.searchParams.getAll("code")??[]),aborted,L(phase)].join(",")+"⟩";
      proof.observe("replyTag (classify "+listener+" "+cb+" "+occupied+")",actual);
      history.push(cb);
    }
    function sent(name,url,init) {
      const term = name==="auth_init"?"some (initRequest "+a+")":name==="auth_exchange"?
        "exchange "+a+" ["+history.join(",")+"]":"cancel "+a+' true false (some "init")';
      assert.equal(new Headers(init.headers).get("content-type"),"application/json");
      assert.ok(init.signal instanceof AbortSignal);
      proof.observe("(("+term+").map wire).getD #[]",[url,init.method,init.redirect,...Object.entries(JSON.parse(init.body)).flat()]);
    }
    return {received,sent};
  }
  async function redirectChecks(requestPlatform) {
    // Use the runtime's built-in Fetch; MockAgent is only its offline dispatcher.
    const undici=require(require("./pi-transport-dependency.cjs")(process.env.PI_ROOT,"undici"));
    const platform="https://platform.deepseek.com", sink="https://fixture.invalid";
    for(const status of [301,302,303,307,308]) {
      const mock=new undici.MockAgent();
      mock.disableNetConnect();
      const seen=[];
      try {
        mock.get(platform).intercept({path:/.*/,method:"POST"}).reply(opts=>{
          seen.push(opts.origin);
          return {statusCode:status,data:"",responseOptions:{headers:{location:sink+"/next"}}};
        }).persist();
        mock.get(sink).intercept({path:/.*/,method:/.*/}).reply(opts=>{
          seen.push(opts.origin);return {statusCode:200,data:"{}"};
        }).persist();
        const post=requestPlatform((url,options)=>fetch(url,{...options,dispatcher:mock}));
        for(const name of ["auth_init","auth_exchange","auth_cancel"]) {
          seen.length=0;
          await assert.rejects(post(platform,name,{fixture:"local"},new AbortController().signal,{}),e=>e.code==="no-response");
          assert.deepEqual(seen,[platform]);
          const stage={auth_init:".init",auth_exchange:".exchange",auth_cancel:".cancel"}[name];
          proof.observe("(redirectCandidates (request "+stage+" #[]).redirect [("+status+","+L(sink+"/next")+")]).toArray",
            seen.slice(1));
        }
      } finally {await mock.close();}
    }
  }
  return {fixture,redirectChecks,write:()=>proof.write()};
};
