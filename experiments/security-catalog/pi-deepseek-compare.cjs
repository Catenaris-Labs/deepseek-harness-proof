// Pi's credential store and network are in memory. The pinned SDK constructs
// its real Fetch arguments. No service is contacted and no ambient key is read.
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,root);
const {decl,only,ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle} = require("./oracle.cjs");
const dependency=require("./pi-transport-dependency.cjs");
require(dependency(root,"undici")).install();
const {OpenAI} = require(dependency(root,"openai"));
for(const k of Object.keys(process.env)) if(k.startsWith("OPENAI_")) delete process.env[k];
const ai=n=>file("ai/"+n+".ts");
const get=(tree,names,env={})=>load(declarations(tree,names),"{"+names.join(",")+"}",env);
const registry=ai("src/models"), adapter=ai("src/api/openai-completions");
const identity=get(ai("src/utils/identity"),["mergeClientIdentity","getClientVersion","runtimeDescription","formatUserAgent",
  "matchesHost","OPENCODE_HOST","isOpenCode","getOpenCodeSessionHeaders","getAttributionHeaders","getIdentityHeaders"],{PI_AI_VERSION:"fixture"});
const signals=get(ai("src/utils/abort"),["abortReason","operationSignal","raceWithAbortSignal"]);
const {ModelsError}=get(ai("src/utils/models-error"),["ModelsError","withCauseDetail"],
  get(ai("src/utils/diagnostics"),["formatThrownValue"]));
const resolver=get(ai("src/auth/resolve"),["resolveProviderAuth","resolveProviderAuthWithSignal","overlayEnvAuthContext","resolveApiKey","readCredential"],{...signals,ModelsError});
const methods=["getAuth","getProvider","requireProvider"].map(name=>only(registry,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body).getText());
const Models=load("class Models {"+methods.join("\n")+"}","Models",{...signals,...resolver,...identity,ModelsError,...get(registry,["mergeHeaders"])});
const core=name=>file("coding-agent/src/core/"+name+".ts");
const operations=get(ai("src/utils/model-operations"),["getModelType","isModelType"]);
const composer=get(core("provider-composer"),["rawModelHeaders","resolveConfiguredModelHeaders"],{
  ...operations,...get(core("resolve-config-value"),["resolveHeadersOrThrow"])
});
const runtimeTree=core("model-runtime");
const runtimeMethods=["getAuth","prepareRequest"].map(name=>only(runtimeTree,n=>
  ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body).getText());
const Runtime=load("class Runtime {"+runtimeMethods.join("\n")+"}","Runtime",{
  ...identity,...composer,...get(runtimeTree,["mergeHeaders"]),ModelsError
});
const sdk=core("sdk"), extensionRunnerRef={};
const {buildRequestOptions,transformProviderPayload}=get(sdk,["buildRequestOptions","transformProviderPayload"],{
  extensionRunnerRef,getClientIdentity:()=>undefined,settingsManager:{
    getProviderRetrySettings:()=>({}),getHttpIdleTimeoutMs:()=>30000,getWebSocketConnectTimeoutMs:()=>30000
  }
});
function prepare(manager,model,options) {
  const runtime=Object.assign(new Runtime(),{models:manager,config:{getProvider:()=>undefined},extensionProviders:new Map()});
  return runtime.prepareRequest(model,buildRequestOptions({...options,onPayload:transformProviderPayload}));
}
const {mergeModels,withRemoteCatalog}=get(core("remote-catalog-provider"),["mergeModels","isNewer","remoteModels","withRemoteCatalog"],operations);
const family=get(ai("catalog/families/deepseek"),["DEEPSEEK_COMPAT","DEEPSEEK_V4_THINKING_LEVEL_MAP","DEEPSEEK_V4_FLASH_THINKING_LEVEL_MAP"]);
const {MODELS}=get(ai("catalog/providers/deepseek"),["MODELS"],family);
const helpers=get(ai("src/auth/helpers"),["envApiKeyAuth"]);
const {createProvider}=get(registry,["createProvider"],get(ai("src/utils/model-operations"),["getModelType","isModelType"]));
const provider=get(ai("src/providers/deepseek"),["deepseekProvider"],{...helpers,createProvider,
  DEEPSEEK_MODELS:MODELS,openAICompletionsApi:()=>({stream(){},streamSimple(){}})}).deepseekProvider();
const retries=get(ai("src/utils/provider-retry"),["DEFAULT_MAX_RETRY_DELAY_MS","isProviderError","isRetryableProviderError",
  "createAbortError","validateServerRetryDelayMs","getRetryDelayMs","abortableSleep","retryProviderRequest"],
  get(ai("src/utils/headers"),["headersToRecord"]));
const compat=m=>({...m.compat,supportsStore:false,maxTokensField:"max_tokens",supportsReasoningEffort:true});
const builder=get(adapter,["resolveThinkingTokenBudgetField","resolveClampedThinkingBudget","getCompatCacheControl",
  "buildParams","hasToolHistory"],{
  // Public results of transcript conversion and sampling resolution. These helpers do not receive request options.
  resolveTranscriptTools:()=>({requestTools:[]}),convertMessages:(_,ctx)=>ctx.messages,
  resolveSamplingParams:(_m,_level,sampling)=>sampling
});
const {createClient,getClientApiKey}=get(adapter,["hasHeader","getClientApiKey","createClient"],{...identity,OpenAI});
const send=only(adapter,n=>ts.isTryStatement(n)&&n.tryBlock.statements[0]?.declarationList?.declarations[0]?.name?.getText()==="apiKey");
const statements=Array.from(send.tryBlock.statements);
const until=statements.findIndex(n=>n.getText().includes("await retryProviderRequest("));
assert.ok(until>0);
const dispatch=load("async function dispatch(model,normalizedContext,options){"+
  statements.slice(0,until+1).map(s=>s.getText()).join("\n")+"\nreturn response;}","dispatch",{
    ...retries,createClient,getClientApiKey,...builder,getCompat:compat,
    createGrammarToolInputProperties:()=>new Map(),getDeclaredTools:()=>[],
    ...get(adapter,["resolveCacheRetention"],{getProviderEnvValue:()=>undefined})
  });
const defs=["open HarnessSecurity.PiDeepSeek",
  "def wireFields (p : Packet) := #[p.url,p.verb,p.authorization,p.contentType,p.body]"];
const checks=oracle(out,"PiDeepSeekObservations","PiDeepSeek",defs);
const str=s=>/[\u0000-\u001f]/u.test(s)?"(String.ofList ["+[...s].map(c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])":L(s);
const opt=s=>s===undefined?"none":"(some "+str(s)+")";
const record=v=> typeof v==="object" ? "(.key "+str(v.key)+")" : "."+v;
const fail=(status,hint="",proceed=true)=>({status,hint,proceed});
async function attempt(model,stored,ambient,budget,failures,text,catalog,overlay) {
  const output=overlay?.checks??checks;
  const reads=[],envReads=[],packets=[],grants=[];
  // Other slots deliberately have valid-looking, different values.
  const manager=Object.assign(new Models(),{providers:new Map([[provider.id,catalog?.provider??provider]]),credentials:{read:async id=>{
    reads.push(id);
    if(stored==="readError") throw new Error("fixture store read failed");
    if(id!==provider.id) return {type:"api_key",key:"unrelated-slot"};
    if(stored==="other") return {type:"oauth"};
    return stored==="absent"?undefined:{type:"api_key",key:stored.key};
  }},authContext:{env:async name=>{envReads.push(name);return name==="DEEPSEEK_API_KEY"?ambient:"unrelated-env";}}});
  if(overlay) await overlay.attach(manager);
  const getAuth=manager.getAuth.bind(manager);
  manager.getAuth=async(...args)=>{
    const result=await getAuth(...args);
    if(result) grants.push({source:result.source,bytes:[...result.auth.apiKey].map(c=>c.codePointAt(0))});
    return result;
  };
  const ctx={messages:[{role:"user",content:text}]};
  const publicOpts={temperature:0.2,maxTokens:100};
  const publicOnly=new Proxy(publicOpts,{get(t,k){assert.notEqual(k,"apiKey");assert.notEqual(k,"headers");return t[k];}});
  const body=JSON.stringify(builder.buildParams(model,ctx,publicOnly,compat(model),"short",new Map()));
  const fetch=async(url,init)=>{
    const headers=new Headers(init.headers), i=packets.length;
    packets.push([url,init.method,headers.get("authorization"),headers.get("content-type"),init.body]);
    assert.equal(headers.get("x-stainless-retry-count"),"0");
    assert.equal(init.redirect??"follow","follow");
    assert.equal(init.body,body);
    const f=failures[i];
    if(f) return new Response('{"error":{"message":"offline fixture"}}',{status:f.status,headers:{
      "content-type":"application/json","x-should-retry":f.hint,"retry-after-ms":f.proceed?"0":"10000"
    }});
    return new Response("data: [DONE]\n\n",{status:200,headers:{"content-type":"text/event-stream"}});
  };
  let error;
  try {
    const {model:requestModel,options:requestOptions}=await prepare(manager,model,{...publicOpts,fetch,maxRetries:budget,maxRetryDelayMs:100});
    await dispatch(requestModel,ctx,requestOptions);
  } catch(e){error=e;}
  if(error) {
    // A missing fixture dependency must never count as an authentication refusal.
    assert.ok(error instanceof ModelsError || error instanceof TypeError ||
      error instanceof OpenAI.APIError || error.message.includes("Server requested"),error.stack);
  }
  if(overlay) overlay.checkReads(reads); else assert.deepEqual(reads,["deepseek"]);
  assert.ok(envReads.every(k=>k==="DEEPSEEK_API_KEY"));
  const disk="(fun id => if id = \"deepseek\" then "+record(stored)+" else .key \"unrelated-slot\")";
  const env="(fun id => if id = \"DEEPSEEK_API_KEY\" then "+opt(ambient)+" else some \"unrelated-env\")";
  const store=overlay?overlay.effective(disk):disk;
  const chosen="(resolve "+store+" "+env+").toList";
  output.observe("("+chosen+".map Grant.source).toArray",grants.map(g=>g.source));
  output.observe("("+chosen+".map (fun g => (g.key.toList.map Char.toNat).toArray)).toArray",grants.map(g=>g.bytes));
  const fs="["+failures.map(f=>"⟨true,some "+f.status+","+L(f.hint)+","+f.proceed+"⟩").join(",")+"]";
  const prefix=catalog
    ? 'catalogDispatch (fun base => some (base ++ "/chat/completions")) '+L(model.id)+" "+L(body)+" "+catalog.args
    : "dispatch "+L(model.id)+" "+L(body);
  const term=prefix+" "+store+" "+env+" "+budget+" "+fs;
  output.observe("(("+term+").map wireFields).toArray",packets);
  // Preserve the successful/failed distinction, including rejected HTTP credentials.
  output.observe("(firstHop "+L(model.id)+" "+L(body)+" "+store+" "+env+").isSome",packets.length>0);
  return packets;
}
async function run(){
  for(const m of provider.getModels()){
    // Observe only catalog metadata. Alternate descriptions never start a request.
    for(const overlays of [[],[{...m,name:"revision A"}],[{...m,id:m.id+"-other",name:"other"}],
      [{...m,name:"revision A"},{...m,name:"revision B"}]]) {
      const selected=mergeModels([m],overlays).find(x=>x.id===m.id);
      const entries=overlays.map(x=>"("+L(x.id)+","+L(x.name)+")").join(",");
      checks.observe("catalogField "+L(m.id)+" "+L(m.name)+" ["+entries+"]",selected.name);
    }
    // Restore through the shipped provider wrapper. Every candidate stays on the same mock origin.
    // Only the public path varies so the actual descriptor used by the SDK is observable.
    const base=m.baseUrl;
    for(const localStamp of [undefined,10]) for(const stamp of [undefined,9,10,11]) {
      const entries=[
        {...m,baseUrl:base+"/v1"},
        {...m,baseUrl:base+"/v2"},
        {...m,type:"image",baseUrl:base+"/image"},
        {...m,id:m.id+"-other",baseUrl:base+"/other"},
        {...m,provider:"other",baseUrl:base+"/provider"}
      ];
      const wrapped=withRemoteCatalog(provider,"https://catalog.invalid",localStamp);
      await wrapped.refreshModels({stored:{lastModified:stamp,models:entries},allowNetwork:false,
        signal:new AbortController().signal,publish:async change=>{change.update();return true;}});
      const selected=wrapped.getModels().find(x=>x.id===m.id);
      const stampTerm=n=>n===undefined?"none":"(some "+n+")";
      const args=stampTerm(localStamp)+" "+stampTerm(stamp)+" ["+entries.map(e=>
        "⟨"+L(e.provider)+","+operations.isModelType(e,"chat")+","+L(e.id)+","+L(e.baseUrl)+"⟩").join(",")+"]";
      checks.observe("restoredBase "+L(m.id)+" "+args,selected.baseUrl);
      await attempt(selected,{key:"fixture-value"},undefined,1,[fail(503)],"public catalog turn",{args,provider:wrapped});
    }
    for(const stored of ["absent","other","readError",{key:""},{key:"stored-value"},{key:"  padded "},
      {key:"line\nbreak"},{key:"λ"},{key:"café"}]){
      for(const env of [undefined,"","env-value"])await attempt(m,stored,env,2,[],"fixed public turn");
    }
    for(const schedule of [[fail(503),fail(429)],[fail(400)],[fail(400,"true")],
      [fail(503,"false")],[fail(408,"",false)],[fail(409),fail(503),fail(503)]]){
      for(const budget of [0,1,2]){
        const a=await attempt(m,{key:"first"},undefined,budget,schedule,"a second transcript");
        const b=await attempt(m,"absent","second",budget,schedule,"a second transcript");
        assert.deepEqual(a.map(([u,v,,t,body])=>[u,v,t,body]),b.map(([u,v,,t,body])=>[u,v,t,body]));
      }
    }
  }
  await require("./pi-request-key-compare.cjs")({compiler,root,out,Models,provider,prepare,dispatch});
  const runtimeStore=await require("./pi-overlay-compare.cjs")({compiler,root,out,provider,attempt,signals});
  console.log("Pi DeepSeek SDK trace observations:",checks.write());
  const storedKey=async key=>({read:async id=>{assert.equal(id,"deepseek");return {type:"api_key",key};}});
  const forbiddenRead=async()=>({read:async()=>{throw Error("request key unexpectedly consulted the store");}});
  for(const [name,credentialStore,explicit] of [["PiRedirectObservations",storedKey,false],
    ["PiOverlayRedirectObservations",runtimeStore,false],["PiRequestKeyRedirectObservations",forbiddenRead,true]]) {
    await require("./pi-redirect-compare.cjs")({compiler,root,out,name,runSdk:async (maxRetries,key)=>{
      const model=provider.getModels()[0];
      const manager=Object.assign(new Models(),{providers:new Map([[provider.id,provider]]),
        credentials:await credentialStore(key),
        authContext:{env:async()=>{throw Error("unexpected ambient lookup");}}});
      const {model:requestModel,options:requestOptions}=await prepare(manager,model,{...(explicit?{apiKey:key}:{}),maxRetries,maxRetryDelayMs:100});
      return dispatch(requestModel,{messages:[{role:"user",content:"public redirect fixture"}]},requestOptions);
    }});
  }
}
run().catch(e=>{console.error(e);process.exitCode=1;});
