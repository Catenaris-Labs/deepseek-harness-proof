// Exercise the pinned public adapter entry points, provider auth callbacks and
// fetch construction. Storage, serialization, timeout, file decisions and wire
// are fixture boundaries; every recorded HTTP object is produced by adapter.ts.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {literal,oracle} = require("./oracle.cjs");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const protocol = name => file("llm/llm-deepseek/src/" + name + ".ts");
const value = (tree,names,expression,env={}) => load(declarations(tree,names),expression,env);
const api = value(protocol("messages-api"), ["messagesApiRoot","MESSAGES_FILES_BETA","MESSAGES_TOOL_CHANGES_BETA"],
  "({messagesApiRoot,MESSAGES_FILES_BETA,MESSAGES_TOOL_CHANGES_BETA})");
const baseURL = value(protocol("config"), ["PUBLIC_BASE_URL"], "PUBLIC_BASE_URL");
const version = JSON.parse(fs.readFileSync(path.join(dsh,"packages/llm/llm/package.json"), "utf8")).version;
const attributionHeaders = value(file("llm/llm/src/attribution.ts"),
  ["PRODUCT","launchSuffix","APP_IDENTITY","userAgent","attributionHeaders"],"attributionHeaders",{process:{env:{}},version});
const adapterSource = protocol("adapter").statements.find(ts.isClassDeclaration).getText();
const defs = ["open Inference Authorization Lean",
  'private def j (s : String) := (Json.parse s).toOption.getD .null',
  'private def expose (s : Send) := toJson [toJson s.url,toJson s.verb,toJson s.redirect,s.headers,toJson s.body]'];
const check = oracle(out,"InferenceObservations","Inference",defs);
const json = v => "(j " + literal(JSON.stringify(v)) + ")";
const option = v => v === undefined ? "none" : "(some " + literal(v) + ")";
const leanList = v => "[" + v.join(",") + "]";
class FixtureError extends Error {
  constructor(message,code) { super(message); this.code=code; this.failure={}; }
}
class FileResolutionFailure extends Error {}
async function run(route,entry,mode) {
  const controller = new AbortController(), revoked = new AbortController();
  const connection = {baseURL,apiKeyEnv:"FIXTURE_KEY",models:[],filePolicy:{}};
  const provider = "fixture", user = "local-user";
  const sessionId = entry === "prepared" ? "session-3" : undefined;
  const compact = entry === "prepared";
  const options = {provider,model:"fixture-model",messages:[],signal:controller.signal,sessionId,purpose:compact?"compaction":"turn"};
  const requests = [], sends = [];
  const key = route === "api-key", secret = key ? "fixture-key" : "fixture-account";
  const credentialName = key ? "x-api-key" : "x-dsh-auth-token";
  const ctx = {deepseekAuth:{authorize:async request => {
    requests.push(request);
    if (mode === "missing") return undefined;
    if (mode === "store-error") throw new Error("fixture-store");
    if (mode === "revoked-before") revoked.abort();
    return {headers:{[credentialName]:secret},revoked:revoked.signal};
  }}};
  const plugin = file("llm/llm-deepseek-" + route + "/src/index.ts");
  const resolveAuth = value(plugin,key ? ["resolveAuth"] : ["requestCredential","resolveAuth"],"resolveAuth",{
    ctx,settingsNs:"fixture",name:"fixture",DeepSeekAuthError:FixtureError,LlmError:FixtureError,
    QUOTA_EXCEEDED_CODE:"QUOTA",cancelAccountTasks:()=>{},PROVIDER:provider,signedOutMidRequest:()=>new Error("signed-out")});
  const fileSource = protocol("request-files");
  const actualFiles = load(declarations(fileSource,["providerRejectedFileId","detailNamesFileId","staleMappings"]) +
    "\n" + fileSource.statements.find(n=>ts.isClassDeclaration(n) && n.name?.text==="RequestFiles").getText(),"RequestFiles");
  let attempts = 0, invalidated = 0;
  const usingFiles = mode==="retry" || mode==="exhausted";
  const payload = i => "prepared-payload-" + i;
  const env = {...api,attributionHeaders,LlmAdapter:class {},LlmError:FixtureError,DeepSeekFileStore:class {},
    modelInfo:()=>({}),FileResolutionFailure,
    idleWatchdog:signal=>({signal,pulse(){},next:it=>it.next(),[Symbol.dispose](){}}), timeoutOf:()=>undefined,
    prepareImages:async messages=>({messages,versions:new Map()}),
    RequestFiles:class extends actualFiles {
      beginAttempt(){ super.beginAttempt(); attempts++; }
    },
    prepareFileIds:async(_messages,_versions,files)=>{
      if (mode==="fallback" && attempts===1) throw new FileResolutionFailure();
      if (usingFiles) files.record({variantId:"variant-1"},"image-1",{message:1,image:1});
      return mode==="both-beta" || usingFiles ? new Map([["image","image-1"]]) : new Map();
    },
    inlineImages:m=>m, serialize:()=>({messages:[{content:[{type:mode==="both-beta"?"tool_addition":"text"}]}]}),
    prepareRequestExtensions:async()=>{
      if (mode==="revoked-late") revoked.abort();
      if (mode==="cancel-late") controller.abort();
      return {payload:payload(attempts),accept:async()=>{}};
    },
    providerErrorDetail:()=>"file id expired",providerError:()=>{throw new FixtureError("rejected","STOP")},parseSse:()=>[],translate:async function*(){},
    fetch:async (url,init)=>{
      sends.push([url,init.method,init.redirect,init.headers,init.body]);
      if ((usingFiles && attempts===1) || mode==="exhausted") return new Response("{}",{status:400});
      return new Response("ok");
    }};
  const Adapter = load(adapterSource,"DeepSeekAdapter",env);
  const adapter = new Adapter({options:()=>connection,connect:async()=>connection,resolveAuth,resolveFiles:()=>({invalidate:async()=>{invalidated++;}}),resolveUserId:()=>user});
  if (mode==="cancel-before") controller.abort();
  let failed = false;
  try {
    const stream = entry==="prepared" ? (await adapter.prepareCall(provider,options.model)).stream(options) : adapter.stream(options);
    for await (const _ of stream) {}
  } catch (error) {
    if (error instanceof ReferenceError || error instanceof TypeError) throw error;
    failed = true;
  }
  assert.equal(failed,["exhausted","missing","store-error","revoked-before","revoked-late","cancel-late","cancel-before"].includes(mode));
  assert.equal(requests.length,mode==="cancel-before"?0:1);
  if (requests.length) {
    const request = requests[0];
    assert.equal(request.billing,route);
    assert.deepEqual(request.accepts,[route]);
    assert.deepEqual(request.destination,{url:baseURL});
    assert.deepEqual(request.connections[key?"api-key":"account"],key?{baseURL,reference:"FIXTURE_KEY"}:{baseURL});
    if (key) assert.deepEqual(request.apiKeyHeaders,["x-api-key"]);
  }
  assert.equal(sends.length,usingFiles?2:failed?0:1);
  assert.equal(invalidated,mode==="exhausted"?2:mode==="retry"?1:0);
  const betas = mode==="both-beta"?[api.MESSAGES_FILES_BETA,api.MESSAGES_TOOL_CHANGES_BETA]:usingFiles?[api.MESSAGES_FILES_BETA]:[];
  const expectedFields = i => "⟨"+[literal(payload(i)),literal(user),option(sessionId),compact,leanList(betas.map(literal))].join(",")+"⟩";
  const steps = [];
  if (mode==="fallback") steps.push(".inlineFallback");
  if (usingFiles) steps.push("(.fetch "+expectedFields(1)+" true)");
  if (failed && mode!=="exhausted" && mode!=="missing" && mode!=="store-error") steps.push(".stop");
  // Leave a possible send after the stop or failed credential to test suppression.
  steps.push("(.fetch "+expectedFields(mode==="fallback" || usingFiles?2:1)+" "+(mode==="exhausted")+")");
  if (mode==="exhausted") steps.push("(.fetch "+expectedFields(3)+" true)");
  const reply = mode==="missing"?".absent":mode==="store-error"?'(.failed "STORE")':
    '(.grant ⟨⟨'+[literal(route),literal(baseURL),literal(new URL(baseURL).origin),literal("FIXTURE_KEY")].join(",")+
    '⟩,[('+literal(credentialName)+','+literal(secret)+')]⟩)';
  check.observe("toJson ((execute "+reply+" "+leanList(steps)+").map expose) == "+json(sends),true);
}
(async()=>{
  for (const route of ["api-key","account"]) for (const entry of ["prepared","direct"]) {
    for (const mode of ["ok","missing","store-error","cancel-before","revoked-before","cancel-late","revoked-late","fallback","retry","exhausted","both-beta"]) {
      await run(route,entry,mode);
    }
  }
  console.log("Default inference traces compared:",check.write());
})().catch(e=>{console.error(e);process.exitCode=1;});
