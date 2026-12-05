// Terminal HTTP errors through the real SDK, Pi adapter, lazy stream, agent
// message_end and SessionManager JSONL writer. The fetch never leaves memory.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {literal,oracle}=require("./oracle.cjs");
const {term,leanString}=require("./pi-body-compare.cjs");
const dep=require("./pi-transport-dependency.cjs");
require(dep(root,"undici")).install();
const {OpenAI}=require(dep(root,"openai"));
for(const name of Object.keys(process.env)) if(name.startsWith("OPENAI_")) delete process.env[name];
const get=(t,n,env={})=>load(declarations(t,n),"({"+n.join(",")+"})",env);
const ai=n=>file("ai/src/"+n+".ts"),core=n=>file("coding-agent/src/core/"+n+".ts");
const api=ai("api/openai-responses"),errors=ai("utils/error-body");
const normalization=get(errors,["normalizeProviderError","formatProviderError","extractStatus","extractBody","pickBodyText",
  "isPlainNonEmptyObject","isReadableStreamLike","safeJsonStringify","truncateErrorText","withCauseDetail",
  "MAX_CAUSE_DEPTH","MAX_PROVIDER_ERROR_BODY_CHARS"],get(ai("utils/text"),["ownedSlice"]));
const eventStream=get(ai("utils/event-stream"),["FifoQueue","EventStream","AssistantMessageEventStream"]);
const lazy=get(ai("api/lazy"),["hasResult","forwardStream","createSetupErrorMessage","lazyStream"],eventStream);
const retry=get(ai("utils/provider-retry"),["retryProviderRequest","isProviderError","isRetryableProviderError","createAbortError"],
  get(ai("utils/headers"),["headersToRecord"]));
const fixed=get(api,["hasHeader","getClientApiKey","createClient","CHATGPT_USAGE_URL","CHATGPT_WORKSPACE_LIMIT_HINT"],{
  OpenAI,getCompat:()=>({}),getIdentityHeaders:()=>({})
});
const variable=only(api,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="stream"&&ts.isArrowFunction(n.initializer));
const adapter=(bindings={})=>load("const "+variable.getText(),"stream",{...normalization,...fixed,...retry,...eventStream,
  resolveTranscript:x=>x,getCompat:()=>({}),getConfigurationUpdateEffort:()=>undefined,resolveCacheRetention:()=>"none",
  createGrammarToolInputProperties:()=>undefined,getDeclaredTools:()=>[],buildParams:()=>({input:[],model:"fixture",stream:true}),...bindings});
const stream=adapter();
const {streamAssistantResponse}=get(file("agent/src/agent-loop.ts"),["streamAssistantResponse"],{
  normalizeContext:x=>x,mergeClientIdentity:()=>({}),DEFAULT_AGENT_IDENTITY:{}});
const session=core("agent-session");
const handler=only(session,n=>ts.isPropertyDeclaration(n)&&n.name.getText()==="_handleAgentEvent");
const methodsText=["_emitExtensionEvent","_emit"].map(name=>only(session,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name).getText());
const Handler=load("class Actual {"+[handler.getText(),...methodsText].join("\n")+"}","Actual");
const Manager=methods(core("session-manager"),["appendMessage","_appendEntry","_hasConversation","_persist"],{
  generateId:()=> "new-message",dirname:path.dirname,mkdirSync:fs.mkdirSync,openSync:fs.openSync,writeFileSync:fs.writeFileSync,
  closeSync:fs.closeSync,appendFileSync:fs.appendFileSync});
const folder=fs.mkdtempSync(path.resolve(out,"pi-response-errors-"));
const checks=oracle(out,"PiErrorDisplayObservations","PiErrorDisplay",[`
open PiErrorDisplay PiBody
set_option maxRecDepth 40000
def view (provider : String) (aborted : Bool) (r : PiErrorDisplay.Reply) :=
  (display provider aborted r).message.toArray
`]);
const units=s=>Array.from({length:s.length},(_,i)=>s.charCodeAt(i));
let serial=0;
async function trial(raw,status,provider,abort,key,flushed,failFetch){
  const controller=new AbortController(),model={id:"fixture",provider,api:"openai-responses",baseUrl:"https://api.openai.com/v1"};
  const context={messages:[]},trace=[],finalEvents=[];
  const name=path.join(folder,String(++serial)+".jsonl");
  if(flushed) fs.writeFileSync(name,"");
  const sm=Object.assign(new Manager(),{persist:true,flushed,sessionFile:name,fileEntries:[],byId:new Map(),leafId:null});
  const app=Object.assign(new Handler(),{sessionManager:sm,_entryIdsByMessage:new Map(),_eventListeners:[],_retryAttempt:0,
    _extensionRunner:{emit:async()=>{},emitMessageEnd:async()=>undefined}});
  let attempts=0;
  const fetch=async(url,init)=>{
    attempts++;
    assert.equal(String(url),"https://api.openai.com/v1/responses");
    assert.equal(new Headers(init.headers).get("Authorization"),"Bearer "+key);
    if(failFetch) return failFetch(controller);
    return new Response(raw,{status,headers:{"content-type":"application/json","x-request-id":"fixture-"+serial}});
  };
  const options={apiKey:key,fetch,maxRetries:0,signal:controller.signal,onResponse:e=>{
    assert.ok(!failFetch);assert.equal(e.status,status); if(abort)controller.abort();
  }};
  const source=()=>lazy.lazyStream(model,async()=>stream(model,{},options),{
    onEvent:e=>{assert.equal(e.type,"error");finalEvents.push(e);},
  });
  const final=await streamAssistantResponse(context,{model,convertToLlm:async msgs=>msgs},undefined,
    async e=>{trace.push(e.type);await app._handleAgentEvent(e);},source);
  assert.equal(attempts,1);
  assert.deepEqual(trace,["message_start","message_end"]);
  assert.equal(finalEvents.length,1);assert.equal(finalEvents[0].error,final);
  assert.equal(finalEvents[0].reason,final.stopReason);assert.equal(context.messages[0],final);
  const row=JSON.parse(fs.readFileSync(name,"utf8").trim());
  assert.deepEqual(row.message,JSON.parse(JSON.stringify(final)));assert.equal(row.type,"message");
  return {message:row.message.errorMessage,reason:row.message.stopReason};
}
(async()=>{
  const cases=["","upstream timeout","null","false","0","true",'"scalar"',"{}",'[]','{"error":null}',
    '{"error":false}','{"error":"detail"}','{"error":{"message":"reason","code":"E"}}','{"message":[1,2],"extra":3}',
    '{"error":[1,true]}','{"error":{"1":"one","0":"zero"}}','{"error":{"message":{},"part":"🦊"}}',
    'subscription_sharing_usage_limit_exceeded','subscription_sharing_workplace_individual_usage_limit_exceeded',
    'subscription_sharing_workplace_individual_usage_limit_exceeded subscription_sharing_usage_limit_exceeded'];
  for(const [idx,raw] of cases.entries()) for(const abort of [false,true]){
    const status=[400,401,403,404,409,422,429,500,503][idx%9], provider=idx%3?"openai":"fixture";
    const first=await trial(raw,status,provider,abort,"sk-fixture-first",false);
    const second=await trial(raw,status,provider,abort,"sk-fixture-second",true);
    assert.deepEqual(first,second);
    let parsed;try{parsed=JSON.parse(raw);}catch{}
    const reply="(⟨"+status+","+leanString(raw)+","+term(parsed)+"⟩ : PiErrorDisplay.Reply)";
    const args=literal(provider)+" "+abort+" "+reply;
    checks.observe("view "+args,units(first.message));
    checks.observe("(display "+args+").reason",first.reason);
  }
  // Compare the exact code units across the cap, including an isolated high
  // surrogate retained when a supplementary scalar crosses the slice boundary.
  const long={error:{note:"x".repeat(3990)+"🦊end"}};
  const raw=JSON.stringify(long), observed=await trial(raw,403,"openai",false,"sk-fixture-long",false);
  const predicted="(view \"openai\" false ⟨403, \"\", Value.obj [(\"error\",Value.obj [(\"note\",Value.str (String.ofList (List.replicate 3990 'x') ++ \"🦊end\"))])]⟩)";
  checks.observe(predicted+".size",observed.message.length);
  checks.observe("("+predicted+".extract 3995 4080)",units(observed.message).slice(3995,4080));
  console.log("Pi terminal HTTP error display: "+checks.write()+" differential observations in "+serial+" requests");
  await require("./pi-connection-observations.cjs")(out,trial);
  await require("./pi-stream-failure-compare.cjs")({out,root,folder,get,ai,api,file,load,ts,adapter,lazy,Handler,Manager,streamAssistantResponse});
})().catch(e=>{console.error(e);process.exitCode=1;});
