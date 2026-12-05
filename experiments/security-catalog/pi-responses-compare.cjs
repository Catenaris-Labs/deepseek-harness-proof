// Follow actual fixed-version credential resolution, provider preparation,
// request construction, SDK and Fetch into an offline HTTP dispatcher.
const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,root);
const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle}=require("./oracle.cjs");
const rotation=require("./pi-rotation-compare.cjs");
const dep=require("./pi-transport-dependency.cjs");
const u=require(dep(root,"undici"));u.install();
const {OpenAI}=require(dep(root,"openai"));
for(const k of Object.keys(process.env))if(k.startsWith("OPENAI_"))delete process.env[k];
const ai=n=>file("ai/src/"+n+".ts"),core=n=>file("coding-agent/src/core/"+n+".ts");
const get=(t,n,env={})=>load(declarations(t,n),"({"+n.join(",")+"})",env);
const tree=ai("api/openai-responses"),models=ai("models"),runtime=core("model-runtime");
const identity=get(ai("utils/identity"),["mergeClientIdentity","getClientVersion","runtimeDescription","formatUserAgent",
  "matchesHost","OPENCODE_HOST","isOpenCode","getOpenCodeSessionHeaders","getAttributionHeaders","getIdentityHeaders"],{PI_AI_VERSION:"fixture"});
const operations=get(ai("utils/model-operations"),["getModelType","isModelType"]);
const helpers=get(core("provider-composer"),["rawModelHeaders","resolveConfiguredModelHeaders"],{
  ...operations,...get(core("resolve-config-value"),["resolveHeadersOrThrow"])});
const prep=["getAuth","prepareRequest","streamSimple"].map(name=>only(runtime,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body).getText());
const Runtime=load("class Actual {"+prep.join("\n")+"}","Actual",{...identity,...helpers,...get(runtime,["mergeHeaders"]),
  ModelsError:Error,normalizeContext:c=>bodyFixture.publicBindings.normalizeContext(c),isVirtualModel:()=>false,assertChatModel:m=>assert.equal(m.api,"openai-responses"),
  lazyStream:(_m,run)=>run()});
const extensionRunnerRef={};
const {buildRequestOptions,transformProviderPayload}=get(core("sdk"),["buildRequestOptions","transformProviderPayload"],{
  extensionRunnerRef,getClientIdentity:()=>undefined,settingsManager:{getProviderRetrySettings:()=>({}),getHttpIdleTimeoutMs:()=>30000,getWebSocketConnectTimeoutMs:()=>30000}});
const {createProvider}=get(models,["createProvider"],operations);
const {openaiProvider}=get(ai("providers/openai"),["openaiProvider"],{createProvider,
  ...get(ai("auth/helpers"),["envApiKeyAuth","lazyOAuth"]),OPENAI_MODELS:{},OPENAI_CLASSIFIER_MODELS:{},
  loadOpenAIChatGPTOAuth:async()=>{throw Error("unbound fixture credential store");},
  openAIResponsesApi:()=>({stream:(...args)=>dispatch(...args),streamSimple:(...args)=>{
    const opts=args[2]??{};
    observation.simpleInputs={reasoning:opts.reasoning,samplingParams:opts.samplingParams};
    return simple.streamSimple(...args);
  }}),
  openAIDecisionsApi:()=>({})});
const fast=get(ai("api/simple-options"),["resolveSamplingParams","buildBaseOptions"],{
  clampThinkingLevel:(...args)=>bodyFixture.publicBindings.clampThinkingLevel(...args),clampMaxTokensToContext:(_m,_c,max)=>max});
const retry=get(ai("utils/provider-retry"),["DEFAULT_MAX_RETRY_DELAY_MS","isProviderError","isRetryableProviderError",
  "createAbortError","validateServerRetryDelayMs","getRetryDelayMs","abortableSleep","retryProviderRequest"],get(ai("utils/headers"),["headersToRecord"]));
const fixed=get(tree,["detectSessionAffinityFormat","getCompat","getPromptCacheOptions","getPromptCacheRetention",
  "resolveCacheRetention","isChatGPTSignIn","hasHeader","getClientApiKey","OPENAI_RESPONSES_MIN_OUTPUT_TOKENS",
  "CONFIGURATION_UPDATE_REQUEST_EFFORT","OPENAI_TOOL_CALL_PROVIDERS"],{getProviderEnvValue:()=>undefined});
const publicCode=require("./extract-pi-responses.cjs").publicBuilder(ts,tree,decl,only);
const bodyFixture=require("./pi-body-compare.cjs").create({ai,ts,load,get,out,optionReads:publicCode.reads});
const bodyEnv={...fixed,...bodyFixture.envBody};
const original=get(tree,["buildParams","getConfigurationUpdateEffort"],bodyEnv);
const projected=load(publicCode.functions.join("\n"),"({buildParams,getConfigurationUpdateEffort})",bodyEnv);
const {createClient}=get(tree,["createClient"],{...fixed,...identity,OpenAI});
const block=only(tree,n=>ts.isTryStatement(n)&&n.tryBlock.statements[0]?.declarationList?.declarations[0]?.name.getText()==="apiKey").tryBlock;
const ix=block.statements.findIndex(s=>s.getText().includes("await retryProviderRequest("));
assert.ok(ix>0);
const run=load("async function run(model,normalizedContext,options,compat,configurationUpdateEffort){"+
  Array.from(block.statements).slice(0,ix+1).map(s=>s.getText()).join("\n")+"; return response;}","run",
  {...fixed,...retry,...original,createClient,createGrammarToolInputProperties:bodyFixture.publicBindings.createGrammarToolInputProperties,getDeclaredTools:bodyFixture.publicBindings.getDeclaredTools});
let observation;
function dispatch(model,ctx,opts){
  const compat=fixed.getCompat(model);
  ctx=bodyFixture.publicBindings.resolveTranscript(ctx,compat.supportsMidConvoSystemMessages);
  const grammar=bodyFixture.publicBindings.createGrammarToolInputProperties(
    bodyFixture.publicBindings.getDeclaredTools(ctx.messages),compat.supportsOpenAIGrammarTools);
  observation.bodyInputs=[model,ctx,opts,compat];
  // Neither public projection ever receives the credential or request headers.
  const publicOpts=new Proxy(opts,{get(t,k){assert.notEqual(k,"apiKey");assert.notEqual(k,"headers");return t[k];}});
  observation.bodies=[false,true].map(signed=>{
    const effort=projected.getConfigurationUpdateEffort(model,publicOpts,compat,signed);
    return JSON.stringify(projected.buildParams(model,ctx,publicOpts,compat,grammar,effort,signed));
  });
  return run(model,ctx,opts,compat,original.getConfigurationUpdateEffort(model,opts,compat));
}
const simple=get(tree,["streamSimple"],{...fast,...fixed,stream:dispatch,clampThinkingLevel:(...args)=>bodyFixture.publicBindings.clampThinkingLevel(...args)});
const checks=oracle(out,"PiResponsesObservations","PiResponses",["open PiResponses PiRotation PiOAuth PiGrant PiRedirect PiDeepSeek",
  'def fields (h : Hop) := #[h.target.origin.protocol,h.target.origin.hostname,h.target.origin.port,h.target.pathQuery,h.verb,h.auth.getD "<absent>",h.body.getD "<absent>"]']);
const text=s=>/[\u0000-\u001f]/u.test(s)?"(String.ofList ["+[...s].map(c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])":L(s);
const mkModel=(base,id)=>({provider:"openai",baseUrl:base,api:"openai-responses",id,reasoning:true,input:["text"],
  compat:{supportsMidConvoEffort:true,supportsExplicitPromptCacheMode:true},maxTokens:5000});
async function sample({key,stale=false,profile={},routes=[],budget=0,reject=false}){
  const record=rotation.initial(),grant=rotation.granted(3600);
  record.expires=rotation.clock+(stale?0:900000);record.access=stale?"older":key;
  grant.access_token=key;if(reject)grant.scope="ordinary";
  return rotation.withCredentialStore(record,grant,async(manager,ctx)=>{
    const provider=openaiProvider();
    provider.auth.oauth=manager.providers.get("openai").auth.oauth;
    manager.providers.set("openai",provider);
    manager.getProvider=id=>manager.providers.get(id);
    const rt=Object.assign(new Runtime(),{models:manager,config:{getProvider:()=>undefined},extensionProviders:new Map()});
    const model=mkModel(provider.baseUrl,"fixture-chat");
    Object.assign(model,profile.model);
    const transcript=profile.context??{messages:[{role:"user",content:"ordinary public input"}],tools:[]};
    const mock=new u.MockAgent();mock.disableNetConnect();
    const sentBytes=[];
    // Read the same byte iterator that a network dispatcher receives. Only the
    // in-memory responder downstream uses MockAgent's string-body interface.
    class ByteDispatcher extends u.Dispatcher {
      dispatch(opts,handler){
        const forward=async()=>{
          let body;
          if(opts.body!=null){
            const chunks=[];
            for await(const chunk of opts.body){assert.ok(chunk instanceof Uint8Array);chunks.push(chunk);}
            body=Buffer.concat(chunks);
          }
          sentBytes.push(body);
          mock.dispatch({...opts,body:body?.toString("utf8")},handler);
        };
        forward().catch(error=>handler.onResponseError(null,error));
        return true;
      }
    }
    const old=u.getGlobalDispatcher();u.setGlobalDispatcher(new ByteDispatcher());
    let current=[];const packets=[],statusCodes=[];
    const script=[...routes,200];let i=0;observation={};
    mock.get("https://api.openai.com").intercept({path:/.*/,method:/.*/}).reply(o=>{
      const url=new URL(o.path,o.origin), hdr=new Headers(o.headers);
      const marker=profile.options?.headers?.["x-fixture-private"];
      if(marker!==undefined) assert.equal(hdr.get("x-fixture-private"),marker);
      const status=script[i++];assert.ok(status);
      if(url.pathname==="/v1/responses"){current=[];packets.push(current);assert.equal(hdr.get("x-stainless-retry-count"),"0");}
      current.push([url.protocol,url.hostname,url.port,url.pathname+url.search,o.method,hdr.get("authorization")??"<absent>",o.body??"<absent>"]);
      statusCodes.push(status);
      const headers=status===200?{"content-type":"text/event-stream"}:status===503?
        {"content-type":"application/json","x-should-retry":"true","retry-after-ms":"0"}:{location:"/next?public=1"};
      return {statusCode:status,data:status===200?"data: [DONE]\n\n":'{"error":{"message":"fixture"}}',responseOptions:{headers}};
    }).persist();
    try{
      const options=buildRequestOptions({sessionId:"session-fixture",reasoning:"high",maxTokens:100,temperature:0.25,
        cacheRetention:"long",maxRetries:budget,maxRetryDelayMs:100,signal:ctx.controller.signal,onPayload:transformProviderPayload,...profile.options});
      let err;
      try{await rt.streamSimple(model,transcript,options);}catch(e){err=e;}
      const denied=reject || key==="" || key.includes("🎈");
      if(denied)assert.ok(err,"expected rejected request");
      else if(routes.filter(s=>s===503).length<=budget)assert.ifError(err);
      else assert.ok(err,"expected retry exhaustion");
      const c=rotation.callTerm(ctx),locked=rotation.lockTerm(ctx.locked.length?ctx.locked[0]:record);
      const bodies=observation.bodies??["",""];
      const body="(fun signed => if signed then "+text(bodies[1])+" else "+text(bodies[0])+")";
      const failures=routes.filter(s=>s===503).map(()=>'⟨true,some 503,"true",true⟩');
      const attemptsFor=serialize=>"(attempts stock "+serialize+" false "+c+" "+locked+" "+budget+" ["+failures.join(",")+"])";
      const tries=attemptsFor(body);
      checks.observe(tries+".length",packets.length);
      checks.observe('('+tries+'.map (fun p => #[p.url,p.verb,p.authorization,p.body])).toArray',
        packets.map(([r])=>[r[0]+"//"+r[1]+r[3],r[4],r[5],r[6]]));
      let off=0;
      for(let j=0;j<packets.length;j++){
        const chain=packets[j];
        const first=off;
        const replies=chain.map(()=>{const status=statusCodes[off++];return [301,302,303,307,308].includes(status)?
          "⟨"+status+',some ⟨stock.destination.origin,"/next?public=1"⟩⟩':"⟨"+status+",none⟩";});
        const traceOf=(attempts,view)=>'('+attempts+'['+j+']?.toList.flatMap (fun p => (hops (start stock p) piRedirectLimit.toNat ['+
          replies.join(",")+']).map '+view+')).toArray';
        checks.observe(traceOf(tries,"fields"),chain);
        bodyFixture.compare(...observation.bodyInputs,chain[0][6],undefined,{
          toolInput:profile.toolFields?observation.simpleInputs:undefined,
          expression:serialize=>traceOf(attemptsFor(serialize),"wireFields"),
          expected:chain.map((hop,i)=>[...hop.slice(0,5),sentBytes[first+i]?.toString("hex")??"<absent>"]),
        });
      }
      return packets.map(chain=>chain.map(([scheme,host,port,path,verb,,body])=>[scheme,host,port,path,verb,body]));
    }finally{u.setGlobalDispatcher(old);await mock.close();}
  });
}
(async()=>{
  const stock=await require("./pi-builtin-hook-fixture.cjs")(compiler,root).initialize([],[],true);
  extensionRunnerRef.current=stock.runner;
  for(const stale of [false,true])for(const cfg of [{},{routes:[503,307],budget:1},{routes:[302]},
    {routes:[503],budget:0},{profile:{options:{samplingParams:{temperature:0.75,store:true}}}}]){
    for(const [a,b] of [["fixture-OAuth-A","fixture-OAuth-B"],["sk-fixture-A","sk-fixture-B"]]){
      const left=await sample({stale,key:a,...cfg}),right=await sample({stale,key:b,...cfg});
      assert.deepEqual(left,right);
    }
  }
  for(const prefix of ["sk-","fixture-"]){
    const trial = label => sample({key:prefix+label,routes:[503,307],budget:1,
      profile:{options:{headers:{"x-fixture-private":label}}}});
    assert.deepEqual(await trial("value-a"),await trial("value-b"));
  }
  const declaration=(name,description)=>({name,description,parameters:{type:"object",properties:{}}});
  const old=declaration("read","first"), revised=declaration("read","revised"), extra=declaration("edit","extra");
  const context={systemPrompt:"local policy",tools:[old],messages:[
    {role:"user",content:"ordinary input"},
    {role:"system",timestamp:1,content:"",toolsRemoved:[{name:"read"}]},
    {role:"system",timestamp:2,content:"",toolsAdded:[revised,extra]}]};
  for(const [mid,additional,search] of [[false,false,false],[true,false,true],[true,true,true]]) {
    const profile={context,model:{compat:{supportsMidConvoSystemMessages:mid,supportsAdditionalTools:additional,supportsToolSearch:search}}};
    const sent=await sample({key:"fixture",profile,routes:[307]});
    const body=JSON.parse(sent[0][0].at(-1));
    if(additional) assert.ok(!Object.hasOwn(body,"tools"));
    else assert.deepEqual(body.tools.map(t=>t.description),["revised","extra"]);
  }
  const schema={type:"object",properties:{path:{type:"string"},flags:{type:"array",items:{type:"string"}}},required:["path"]};
  const strictTool={name:"inspect",description:"fixture",parameters:schema,constrainedSampling:{type:"json_schema",strict:"require"}};
  const chain=await sample({key:"fixture",routes:[307],profile:{toolFields:true,context:{tools:[strictTool],messages:[]},
    model:{compat:{supportsStrictMode:true}}}});
  for(const hop of chain[0]) {
    const wire=JSON.parse(hop.at(-1)).tools[0];
    assert.equal(wire.strict,true);
    assert.equal(wire.parameters.additionalProperties,false);
    assert.deepEqual(wire.parameters.required,["path","flags"]);
    assert.deepEqual(wire.parameters.properties.flags.anyOf[1],{type:"null"});
  }
  const ordinary=await sample({key:"sk-fixture"}),signed=await sample({key:"fixture-OAuth"});
  const ordinaryBody=JSON.parse(ordinary[0][0].at(-1)),signedBody=JSON.parse(signed[0][0].at(-1));
  assert.equal(ordinaryBody.temperature,0.25);
  assert.ok(!Object.hasOwn(signedBody,"temperature"));
  await sample({stale:true,key:"dummy",reject:true});
  for(const key of ["","🎈","dummy  "])await sample({key});
  const transcript={messages:[
    {role:"system",content:[{type:"text",text:"use tools"}],toolsAdded:[{name:"echo",description:"public",parameters:{type:"object",properties:{}}}]},
    {role:"user",content:"ordinary public input"}]};
  for(const provider of ["openai","github-copilot","xai"])
    for(const apiKey of ["fixture","sk-fixture",undefined])
      for(const options of [
        {},{reasoningEffort:"high",maxTokens:1,temperature:0,reasoningSummary:"concise",cacheRetention:"long"},
        {maxTokens:0,env:{PI_CACHE_RETENTION:"long"},sessionId:"a".repeat(63)+"🎈end"},
        {cacheRetention:"none",serviceTier:"flex",reasoningSummary:"detailed",toolChoice:"required"},
        {samplingParams:{temperature:undefined,model:"selected",include:null,store:true},reasoningEffort:"low"},
      ]){
        const m={...mkModel("https://api.openai.com/v1","fixture"),provider,
          thinkingLevelMap:{high:"medium",xhigh:null},samplingParams:{temperature:0.5},
          samplingParamsByThinkingLevel:{low:{store:false,model:"level"}}};
        const opts={...options,apiKey};
        bodyFixture.compare(m,transcript,opts,fixed.getCompat(m));
      }
  for(const reasoning of [false,true])for(const supports of [false,true]){
    const model={...mkModel("https://api.openai.com/v1","fixture"),reasoning,
      compat:{supportsMaxOutputTokens:supports,supportsMidConvoEffort:supports,
        supportsLongCacheRetention:supports,supportsExplicitPromptCacheMode:false},
      thinkingLevelMap:{off:null,high:null,medium:"medium"}};
    for(const opts of [undefined,{apiKey:"sk-fixture",maxTokens:-2,cacheRetention:"long",reasoningEffort:"high",temperature:0},
      {apiKey:"fixture",reasoningEffort:"max",samplingParams:{prompt_cache_retention:"24h",store:undefined}}])
      bodyFixture.compare(model,transcript,opts,fixed.getCompat(model));
  }
  const model=mkModel("https://api.openai.com/v1","fixture"), compat=fixed.getCompat(model);
  const bodyFor=(host,opts)=>bodyFixture.compare(model,transcript,{apiKey:"sk-fixture",...opts},compat,undefined,host);
  const before={proc:{PRIVATE:"secret-A",PI_CACHE_RETENTION:"long"},bun:false};
  const after={proc:{PRIVATE:"secret-B",PI_CACHE_RETENTION:"long"},bun:false};
  assert.deepEqual(bodyFor(before,{env:{PRIVATE:"one"}}),bodyFor(after,{env:{PRIVATE:"two"}}));
  const fallback={proc:{},bun:true,raw:"PRIVATE=abc\0PI_CACHE_RETENTION=long"};
  const skipped={...fallback,proc:{PRIVATE:"present"}};
  const fromFile=bodyFor(fallback,{}),fromProcess=bodyFor(skipped,{});
  assert.notDeepEqual(fromFile,fromProcess);
  assert.deepEqual(bodyFor(fallback,{cacheRetention:"short"}),bodyFor(skipped,{cacheRetention:"short"}));
  await require("./pi-request-tools-compare.cjs").scenarios(sample,assert);
  console.log("Pi resolved tool fields:",bodyFixture.writeToolFields());
  console.log("Pi Responses credential-to-dispatch observations:",checks.write());
  console.log("Pi strict schema observations:",bodyFixture.checkSchemas());
  console.log("Pi transcript tool observations:",bodyFixture.checkTranscript());
  console.log("Pi translated request body observations:",bodyFixture.write());
  console.log("Pi serialized body and dispatch bytes:",bodyFixture.writeBytes());
})().catch(e=>{console.error(e);process.exitCode=1;});
