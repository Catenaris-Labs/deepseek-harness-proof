// Compare default provider wiring, real cache and GET construction with Lean.
// The HTTP boundary and the credential records are in-memory observations.
const assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const {isDeepStrictEqual}=require("node:util");
const {literal:L,oracle}=require("./oracle.cjs");
module.exports=function create({compiler,dsh,out}){
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const defs=["open ModelListing Authorization Lean",
    'private def j (s : String) := (Json.parse s).toOption.getD .null',
    'private def http : Option Http → Json | none => .null | some h => toJson [toJson h.url,toJson h.verb,toJson h.redirect,h.headers]',
    'private def state (s : Cache) := toJson [toJson s.scope,toJson s.generation,toJson s.busy.isSome,toJson s.listing,toJson s.settled,toJson s.failing,toJson s.closed]'];
  const check=oracle(out,"ModelListingObservations","ModelListing",defs);
  const tree=f=>file("llm/llm-deepseek/src/"+f+".ts");
  const body=t=>t.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
  const misc=tree("listing"),host=tree("host"),cache=tree("listing-cache");
  const api=(t,n,env={})=>load(declarations(t,[n]),n,env);
  const json=v=>"(j "+L(JSON.stringify(v))+")";
  const serialize=api(tree("auth-headers"),"serializeAuthHeaders");
  const URLof=api(misc,"modelListingURL");
  const identity=file("llm/llm/src/attribution.ts");
  const version=require("node:fs").readFileSync(require("node:path").join(dsh,"packages/llm/llm/package.json"),"utf8");
  const attribution=load(declarations(identity,["PRODUCT","launchSuffix","APP_IDENTITY","userAgent","attributionHeaders"]),
    "attributionHeaders",{version:JSON.parse(version).version,process:{env:{}}});
  const attr=attribution();
  const hash=h=>createHash("sha256").update(serialize(h)).digest("hex");
  const headerDigest=h=>h===undefined?"":hash(h);
  class E extends Error {constructor(message,code,opts){super(message,opts);this.code=code;}}
  const timers={setTimeout:()=>({unref(){}}),clearTimeout(){}};
  const makeCache=deadline=>load(body(cache),"ModelListingCache",{createHash,serializeAuthHeaders:serialize,...timers,LISTING_TIMEOUT:"MODEL_LISTING_TIMEOUT",
    MAX_TIMER_DELAY_MS:2147483647,deepEqualJson:isDeepStrictEqual,deadline});
  const Cache=makeCache(signal=>({signal,[Symbol.dispose](){}}));
  const protocolBase=decl(tree("config"),"PUBLIC_BASE_URL").initializer.text;
  const protocol=tree("config");
  const bindings={MAX_TIMER_DELAY_MS:2147483647,deepEqualJson:isDeepStrictEqual,
    // Retry policy is an independent return field; the listing resolver never consults it.
    resolveRetryPolicy:()=>({})};
  for(const relative of ["defaults","request-pricing","models"]){
    const imported=protocol.statements.find(n=>ts.isImportDeclaration(n)&&n.moduleSpecifier.text==="./"+relative+".ts");
    const names=imported.importClause.namedBindings.elements.map(n=>n.name.text),source=tree(relative);
    const text=declarations(source,relative==="models"?["OFFICIAL_CONTEXT_WINDOW",...names]:names);
    Object.assign(bindings,load(text,"({"+names.join(",")+"})"));
  }
  const configNames=["BASE_URL_ENV","MODEL_MODALITIES","PUBLIC_BASE_URL","resolveModels","resolveAdapterOptions","isBuiltInCatalog"];
  const protocolOps=load(declarations(protocol,configNames),"({resolveAdapterOptions,isBuiltInCatalog})",bindings);
  const timing=load(declarations(tree("listing-config"),["DEFAULT_MODELS_TIMEOUT_MS","DEFAULT_MODELS_MAX_AGE_MS","resolveListingTiming"]),
    "resolveListingTiming",bindings);
  const resolvers={};
  for(const route of ["key","account"]){
    const apiKey=route==="key",kind=apiKey?"api-key":"account";
    const cfg=file("llm/llm-deepseek-"+kind+"/src/config.ts");
    const modelConfig=api(cfg,apiKey?"resolveAdapterOptions":"resolveAccountOptions",{
      resolveProtocolOptions:protocolOps.resolveAdapterOptions,...protocolOps,credentialRef:v=>v,
      resolveListingTiming:timing,modelListingURL:URLof,OFFICIAL_ORIGIN:new URL(protocolBase).origin});
    const tree=file("llm/llm-deepseek-"+kind+"/src/index.ts"),apply=decl(tree,"apply");
    const make=only(apply,n=>ts.isCallExpression(n)&&n.expression.getText()==="createModelListingCache");
    const callbacks=make.arguments[3].getText();
    const registration=only(apply,n=>ts.isCallExpression(n)&&n.expression.getText()==="registerDeepSeekProvider");
    const connect=registration.arguments[2].properties.find(p=>p.name.getText()==="connect").initializer.getText();
    resolvers[route]={modelConfig,connect:(opts,cache)=>load("const connect="+connect,"connect",{
      options:()=>opts,settings:()=>opts,listings:cache,catalog:cache,connectionOf:(...args)=>args}),callbacks:(ctx,opts)=>load(declarations(tree,[apiKey?"resolveAuth":"requestCredential"])+"\nconst callbacks="+callbacks,"callbacks",{
      ctx,settingsNs:"fixture",name:"fixture",DeepSeekAuthError:E,LlmError:E,INVALID_CREDENTIAL_CODE:"INVALID_CREDENTIAL",
      options:()=>opts,settings:()=>({protocol:opts,catalog:opts.catalog})})};
  }
  for(const base of [protocolBase,"https://api.deepseek.com:443/route/v1","https://catalog.invalid/x","http://localhost:8100/test"]){
    for(const builtin of [true,false])for(const route of ["account","key"]){
      const config={baseURL:base,...route==="key"&&!builtin?{models:[{id:"fixture-custom"}]}:{}};
      const resolved=resolvers[route].modelConfig(config);
      const url=(resolved.listing??resolved.catalog)?.url;
      check.observe("toJson (configured ."+route+" "+L(new URL(base).origin)+" "+builtin+") == "+json(url??null),true);
    }
  }
  function cacheFor(deps,fetch,now=()=>100,CacheClass=Cache){
    const transport=load(body(misc),"requestModelListing",{APP_IDENTITY:{product:"fixture"},attributionHeaders:attribution,fetch,
      LlmError:E,timeoutOf:()=>undefined});
    const create=api(host,"createModelListingCache",{ModelListingCache:CacheClass,requestModelListing:transport,
      console:{error(){},warn(){}},Date:{now}});
    return create({effect(){},emit(){}},"fixture","fixture",deps);
  }
  const settings=origin=>({url:URLof(origin),maxAgeMs:0,timeoutMs:5000});
  const response=id=>({ok:true,text:async()=>JSON.stringify({data:[{id:String(id)}]})});
  async function routeCase(service,c,connection,requestedBase){
    const key=c.route==="api-key",route=key?"key":"account",origin=new URL(requestedBase).origin;
    const selected=resolvers[route].modelConfig({...c.defaultConfig?{}:{baseURL:requestedBase},
      ...key&&c.customModels?{models:[{id:"fixture-custom"}]}:{}});
    const next=resolvers[route].modelConfig({...c.defaultConfig?{}:{baseURL:connection},
      ...key&&!c.defaultConfig?{apiKeyEnv:"MODEL_KEY"}:{}});
    const opts=key?next:{...next.protocol,catalog:next.catalog};
    const deps=resolvers[route].callbacks({deepseekAuth:service},opts);
    let issuedHeaders;
    const hooked={...deps,credential:async url=>(issuedHeaders=await deps.credential(url))};
    const sends=[];
    const cache=cacheFor(hooked,async(url,init)=>{
      sends.push([url,init.method,init.redirect,init.headers]);
      assert.deepEqual(Object.keys(init).sort(),["headers","method","redirect","signal"]);
      if(c.failHTTP)throw Error("fixture network status");
      return response(1);
    });
    const ctl=new AbortController();if(c.aborted)ctl.abort();
    if(c.closedCache)await cache.dispose();
    try{await resolvers[route].connect(selected,cache)(ctl.signal);}catch(error){
      if(error instanceof ReferenceError||error instanceof TypeError)throw error;
      if(!ctl.signal.aborted&&!["INVALID_CREDENTIAL","STORE"].includes(error.code))throw error;
    }
    await cache.dispose();assert.ok(sends.length<=1);
    return {origin,route,connection:key?next.baseURL:next.protocol.baseURL,ref:key?next.apiKeyEnv:"DEEPSEEK_API_KEY",sends,issuedHeaders,disabled:key&&selected.listing===undefined};
  }
  function record(id,inputs,c,probe,reads){
    defs.push(...inputs);
    const conn="⟨"+L(probe.connection)+","+L(probe.ref)+"⟩";
    const g="(grant ."+probe.route+" "+L(probe.origin)+" "+id+"U "+conn+" "+id+"S)";
    check.observe("("+g+".reads.map (fun p=> #[p.1,p.2])).toArray",reads);
    const view="view "+(c.closedCache?"(dispose {})":"{}")+" "+L(probe.origin)+" "+g+".outcome (fun _=>"+
      L(headerDigest(probe.issuedHeaders))+') [(catalogAgentKey,catalogAgent)] 1 0 0 '+!!c.aborted;
    check.observe("http ("+view+").2 == "+json(probe.sends[0]??null),true);
  }
  async function redirects(){
    const origin="https://catalog.invalid",url=URLof(origin);
    for(const status of [200,301,302,303,307,308])for(const relative of [false,true]){
      const hops=[],location=relative?"/next":"https://another.invalid/next";
      // Replace only the wire dispatcher. Node fetch still interprets the
      // redirect mode and constructs any subsequent requests itself.
      const dispatcher={dispatch(opts,h){
        hops.push(new URL(opts.path,opts.origin).href);
        if(hops.length>1)throw Error("unexpected extra transport dispatch");
        const ctrl={abort(){},resume(){},pause(){}},ok=status===200;
        const bytes=Buffer.from(JSON.stringify({data:[{id:"1"}]}));
        const label=ok?"OK":"Redirect";
        if(typeof h.onRequestStart==="function"){
          h.onRequestStart(ctrl);h.onResponseStart(ctrl,status,ok?{}:{location},label);
          if(ok)h.onResponseData(ctrl,bytes);h.onResponseEnd(ctrl,{});
        }else{
          h.onConnect(()=>{});h.onHeaders(status,ok?[]:[Buffer.from("location"),Buffer.from(location)],()=>{},label);
          if(ok)h.onData(bytes);h.onComplete([]);
        }
        return true;
      }};
      let mode;
      const net=(u,opts)=>{mode=opts.redirect;return fetch(u,{...opts,dispatcher});};
      const cache=cacheFor({settings:()=>settings(origin),credential:async()=>({"x-api-key":"fixture"})},net);
      const v=await cache.view(settings(origin));
      assert.equal(v.listing!==undefined,status===200);
      assert.equal(cache.failing,status!==200);assert.equal(hops[0],url);
      check.observe("toJson (redirectStep "+L(mode)+" "+status+" (some "+L(location)+")) == "+json(hops.slice(1)),true);
      await cache.dispose();
    }
  }
  async function histories(){
    const origin="https://catalog.invalid";
    const cfg=settings(origin),jobs=[],auth={headers:{"x-api-key":"sample-a"}};
    const active=cacheFor({settings:()=>cfg,credential:async()=>auth.headers},async()=>{
      const promise=Promise.withResolvers();jobs.push({promise,generation:active.generation});return await promise.promise;
    });
    const sample=()=>[active.scope??null,active.generation,!!active.inflight,active.listing?Number(active.listing.entries[0].id):null,
      active.settledAt!==undefined,active.failing,active.closed];
    let previous="h0",n=0;
    defs.push("private def h0 : Cache := {}");
    const pending=[],tick=()=>new Promise(resolve=>setImmediate(resolve));
    function step(term){
      const next="h"+(++n);defs.push("private def "+next+" : Cache := "+term);
      check.observe("state "+next+" == "+json(sample()),true);previous=next;
    }
    async function access(){
      const before=jobs.length;
      pending.push(active.view(cfg));await tick();
      const headers=auth.headers;
      const g=headers?'(.grant ⟨⟨"api-key",'+L(cfg.url)+','+L(origin)+',"K"⟩,[("x-api-key",'+L(headers["x-api-key"])+')]⟩)':".absent";
      const term="view "+previous+" "+L(origin)+" "+g+" (fun _=>"+L(headerDigest(headers))+") [] "+(before+1)+" 0 0 false";
      check.observe("("+term+").2.isSome",jobs.length>before);step("("+term+").1");
    }
    async function finish(idx,value){
      const job=jobs[idx];if(value===null)job.promise.reject(Error("fixture load"));else job.promise.resolve(response(value));await tick();
      step("(cleanup (complete "+previous+" "+job.generation+" "+(value===null?"none":"(some "+value+")")+") "+(idx+1)+")");
    }
    await access();await access();auth.headers={"x-api-key":"sample-b"};await access();await finish(0,10);await finish(1,20);
    await access();await finish(2,null);await access();active.invalidate();step("(rescope "+previous+" "+previous+".scope)");
    await finish(3,30);await access();auth.headers=undefined;await access();await finish(4,40);
    auth.headers={"x-api-key":"sample-c"};await access();const closed=active.dispose();step("(dispose "+previous+")");await finish(5,50);
    await closed;await Promise.all(pending);
  }
  async function refreshes(){
    let clock=100;
    const first={...settings("https://catalog.invalid"),maxAgeMs:100},second={...settings("https://other.invalid"),maxAgeMs:100};
    let activeSettings=first;
    const reads=[],sends=[];
    const headers={"x-api-key":"sample"},digest=hash(headers);
    const cache=cacheFor({settings:()=>activeSettings,credential:async url=>{reads.push(url);return headers;}},
      async(url,init)=>{sends.push(url);assert.equal(init.headers["x-api-key"],"sample");return response(sends.length);},()=>clock);
    const tick=()=>new Promise(resolve=>setImmediate(resolve));
    const urlOrigin=url=>new URL(url).origin;
    let prev="refresh0",n=0;
    defs.push("private def refresh0 : Cache := {}");
    for(const [time,config,automatic] of [[100,first,false],[90,first,false],[199,first,false],
      [200,first,false],[210,second,true],[250,undefined,true],[270,first,true]]){
      clock=time;activeSettings=config;
      const oldSettled=cache.settledAt,before=sends.length,readAt=reads.length;
      if(automatic)await cache.refresh(first);else await cache.view(config);
      await tick();
      let next;
      if(config===undefined){
        next="rescope "+prev+" "+prev+".scope";
        assert.equal(reads.length,readAt);assert.equal(sends.length,before);
      }else{
        assert.deepEqual(reads.slice(readAt),[config.url]);
        const term="view "+prev+" "+L(urlOrigin(config.url))+' (.grant ⟨⟨"api-key",'+L(config.url)+','+
          L(urlOrigin(config.url))+',"K"⟩,[("x-api-key","sample")]⟩) (fun _=>'+L(digest)+") [] "+
          (before+1)+" ("+(oldSettled===undefined?0:time-oldSettled)+") 100 false";
        const step="refreshView"+n;defs.push("private def "+step+" := "+term);
        check.observe("toJson ("+step+".2.map Http.url) == "+json(sends.slice(before)[0]??null),true);
        next=sends.length>before?"cleanup (complete "+step+".1 "+cache.generation+" (some "+sends.length+")) "+sends.length:step+".1";
      }
      const nextName="refresh"+(++n);defs.push("private def "+nextName+" : Cache := "+next);prev=nextName;
      const v=cache.current();
      check.observe("toJson ["+prev+".scope.isSome,"+prev+".busy.isSome] == "+json([v.authenticated,!!cache.inflight]),true);
      check.observe("toJson "+prev+".listing == "+json(v.listing?Number(v.listing.entries[0].id):null),true);
    }
    await cache.dispose();
  }
  function accountCache(service,fetch,deadline,now) {
    const selected=resolvers.account.modelConfig({});
    const options={...selected.protocol,catalog:selected.catalog};
    const deps=resolvers.account.callbacks({deepseekAuth:service},options);
    const cache=cacheFor(deps,fetch,now,makeCache(deadline));
    return {cache,settings:selected.catalog,digest:hash};
  }
  return {accountCache,routeCase,record,histories,redirects,refreshes,disabled(c,p,reads){
    assert.deepEqual(reads,[]);assert.deepEqual(p.sends,[]);
    check.observe("(configured .key "+L(p.origin)+" "+!c.customModels+").isSome",false);
  },write:()=>check.write()};
};
