// Execute pinned auth candidates, account resolution and both Web transports.
// Credentials, configuration, session storage and fetch are in-memory fixtures.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {literal:L,oracle}=require("./oracle.cjs");
const defs=["open Authorization WebEgress Lean",
  "private def j (s : String) := (Json.parse s).toOption.getD .null",
  "private def objHeaders (h : Headers) := Json.mkObj (h.map (fun (n,v) => (n,toJson v)))",
  'private def outcomeTag : Authorization.Reply Issued → String | .grant g => g.target.kind | .failed c => c | .absent => "absent"'];
const catalog=require("./listing-compare.cjs")({compiler,dsh,out});
const files=require("./files-compare.cjs");
const check=oracle(out,"EgressObservations","WebEgress",defs);
const auth=file("account/deepseek-auth/src/index.ts"),account=file("account/deepseek-account/src/index.ts");
const messages=file("web/web-search-deepseek/src/provider.ts"),settings=file("web/web-search-deepseek/src/index.ts");
const transport=file("web/web-deepseek-api/src/transport.ts"),targets=file("web/web-deepseek-api/src/index.ts");
const get=(tree,ids,env={})=>load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
const constants=get(messages,["DEEPSEEK_DEFAULT_BASE_URL","DEEPSEEK_DEFAULT_API_VERSION","DEEPSEEK_DEFAULT_MODEL",
  "DEEPSEEK_DEFAULT_MAX_TOKENS","DEEPSEEK_DEFAULT_MAX_USES","USER_AGENT"]);
class FixtureError extends Error{constructor(message,code){super(message);this.code=code;}}
const webErr={WebError:FixtureError};
const msgHelpers=get(messages,["requestSignal","resolveCredential","abortable","throwIfSearchAborted","isAbortError","searchAborted",
  "accountSignedOutError","searchEndpointError"],webErr);
const offer=get(settings,["resolveOptions"],{...constants,credentialRef:x=>x,name:"web-search-deepseek",
  SEARCH_BASE_URL_ENV:"SEARCH_BASE_URL",launchEnvironmentOf:()=>new Map()}).resolveOptions;
const targetEnv={name:"web-deepseek-api",DEEPSEEK_API_KEY:"DEEPSEEK_API_KEY",credentialRef:x=>x};
const resolveTarget=get(targets,["resolveTarget","isCandidate","unresolved","unresolvedSource","missingMessage","nonEmpty",
  "errorMessage","assertNever","TOOLS_PATH","CAPABILITY","CONVERSATION_RULE"],targetEnv).resolveTarget;
const protocol=get(file("account/deepseek-account/src/protocol.ts"),["ACCOUNT_TOKEN_HEADER"]);
const apiKey=get(file("credentials/credentials/src/api-key.ts"),["LEGAL_API_KEY","normalizeApiKey"]);
const std="https://api.deepseek.com",alt="https://fixture.invalid",base=constants.DEEPSEEK_DEFAULT_BASE_URL;
const json=v=>"(j "+L(JSON.stringify(v))+")";
const urlTerm=u=>"⟨"+[u.origin,u.username,u.password,u.hostname].map(L).join(",")+"⟩";
const list=xs=>"["+xs.join(",")+"]";
let count=0;
async function scenario(c){
  const {mode,route="account",billing="auto",acct=std,keyBase=std,inference=std,issuer="https://issuer.invalid",
    token="fixture-account",key="fixture-key",searchBase=base,available=true,closed=false,removing=false,
    storeFail=false,noSession=false,late=false,replace=false}=c;
  const id="eg"+count++,reads=[],audits=[],sends=[];
  const cfg={baseURL:searchBase,apiKeyEnv:"SEARCH_KEY",model:"fixture-model",apiVersion:"v",maxUses:3,maxTokens:32};
  const agent={session:{requestContext:()=>({provider:route}),append:(tag,data)=>{audits.push({tag,data});if(late)abort.abort();}}};
  const abort=new AbortController();
  const ctx={get:n=>n==="deepseekAccount"?(available?accountService:undefined):n==="agents"?{currentInitiator:()=>noSession?undefined:agent}:undefined,
    credentials:{readRecord:async()=>{reads.push(["account",activeEndpoint]);return token===null?undefined:
      {kind:"grant",payload:{token,issuer,version:1}};}}};
  const A=methods(account,["resolveToken","resolveRequestCredential"],{KEY:"account",PlatformAuthError:FixtureError,...protocol,
    grant:{safeParse:data=>({success:true,data})}});
  const accountService=Object.assign(new A(),{ctx,closed,removing:removing?{}:undefined,inferenceOrigin:inference,
    origin:"https://issuer.invalid",signedOut:new AbortController()});
  let activeEndpoint;
  const readAccount=accountService.resolveRequestCredential.bind(accountService);
  accountService.resolveRequestCredential=url=>{activeEndpoint=url;return readAccount(url);};
  const Auth=methods(auth,["order","routeKind","candidate","candidates","authorize","apiKey","account"],{
    ...apiKey,DEEPSEEK_API_KEY:"DEEPSEEK_API_KEY",DeepSeekAuthError:FixtureError,DeploymentError:FixtureError,
    unusableKey:()=>"fixture rejected value",resolveCredentialRef:async(_ctx,ref)=>{
      reads.push(["api-key",ref]);if(replace)cfg.baseURL=alt+"/changed";
      if(storeFail)throw new FixtureError("fixture store","STORE");return key??undefined;
    },credentialRefConfigured:()=>!!key
  });
  const service=Object.assign(new Auth(),{ctx,connections:new Map([
    ["account",{route:"account",connection:()=>({baseURL:acct})}],
    ["api-key",{route:"api-key",connection:()=>({baseURL:keyBase,reference:"MODEL_KEY"})}]
  ])});ctx.deepseekAuth=service;
  const rawFetch=async(url,init)=>{sends.push({url,method:init.method,redirect:init.redirect,headers:init.headers,body:JSON.parse(init.body)});
    return {ok:true,json:async()=>({content:[]})};};
  let request;
  const originalCandidates=service.candidates.bind(service);
  service.candidates=r=>{request=r;return originalCandidates(r);};
  let result,listing,fileResult;
  try {
    if(mode==="file-upload"){
      fileResult=await files.withService(service,route);
    }else if(mode==="listing"){
      listing=await catalog.routeCase(service,c,route==="api-key"?keyBase:acct,c.listingBase??std);
      if(listing.disabled){catalog.disabled(c,listing,reads);return;}
    }else if(mode==="messages"){
      const Msg=methods(messages,["search","authHeaders"],{...constants,...msgHelpers,...webErr,fetch:rawFetch,mapAnthropicResponse:()=>({})});
      await Object.assign(new Msg(),{resolveOptions:()=>offer(ctx,cfg)}).search({query:"public fixture query"},abort.signal);
    }else if(mode==="search"||mode==="fetch"){
      const api=get(transport,["dispatchDeepSeekWeb","authorize","resolveCredential","abortable","throwIfSearchAborted",
        "searchAborted","isAbortError","requestSignal","credentialWithdrawnError","searchEndpointError","USER_AGENT"],{...webErr,fetch:rawFetch});
      const target=resolveTarget(ctx,mode,{billing},route);
      await api.dispatchDeepSeekWeb(target.auth,{body:{public:true},decode:x=>x,guidance:target.guidance,headers:{"x-extra":"public"}});
    }else{
      request={consumer:"fixture",route,billing,accepts:c.accepts??["account","api-key"],destination:c.destination??{url:std+"/v1"},
        apiKeyHeaders:c.headers};
      const v=await service.authorize(request);
      result=v?{kind:v.kind,headers:v.headers,endpoint:v.endpoint}:{kind:"absent"};
    }
  }catch(e){if(!request)throw new Error(JSON.stringify(c)+" "+e.stack);if(e instanceof ReferenceError||e instanceof TypeError&&e.code!=="ERR_INVALID_URL")throw e;
    result={kind:e.code??e.name};}
  assert.ok(request,"fixture did not reach authorization");
  const isMsg=mode==="messages",isWeb=isMsg||mode==="search"||mode==="fetch";
  const routeKind=noSession&&isMsg?"":route==="account"||route==="api-key"?route:"";
  const connBase=isMsg?searchBase:keyBase, ref=isMsg?"SEARCH_KEY":"MODEL_KEY";
  const urls=new Set([acct,connBase,issuer]);
  if(listing)urls.add(listing.connection);
  if(request.destination.url!==undefined)urls.add(request.destination.url);
  else for(const k of [acct,connBase]){try{urls.add(new URL(k).origin+request.destination.path);}catch{}}
  let parse="none";
  for(const url of urls){try{const u=new URL(url);parse="if raw = "+L(url)+" then some "+urlTerm(u)+" else "+parse;}catch{}}
  const inputStart=defs.length;
  defs.push("private def "+id+"U (raw : String) : Option Url := "+parse);
  const connection=k=>"some ⟨"+L(k==="account"?acct:connBase)+","+L(k==="account"?"DEEPSEEK_API_KEY":ref)+"⟩";
  defs.push("private def "+id+"C (kind : String) : Option Connection := if kind = \"account\" then "+connection("account")+" else "+connection("api-key"));
  const grant=token===null?".absent":"(.grant ⟨"+L(token)+","+urlTerm(new URL(issuer))+"⟩)";
  const keyRead=storeFail?'(.failed "STORE")':key===null?".absent":"(.grant "+L(key.trim())+")";
  defs.push("private def "+id+"S : Stores := ⟨fun _ => "+keyRead+",⟨"+[available,closed,removing,L(inference),L("https://issuer.invalid"),grant].join(",")+"⟩,fun _ => false⟩");
  if(fileResult){files.record(id,defs.splice(inputStart),route,fileResult,reads);return;}
  if(listing){catalog.record(id,defs.splice(inputStart),c,listing,reads);return;}
  const headers=request.apiKeyHeaders??["authorization"];
  const dst=request.destination.url!==undefined?"(.absolute "+L(request.destination.url)+")":"(.path "+L(request.destination.path)+")";
  defs.push("private def "+id+"R : Request := ⟨"+dst+","+L(request.billing??"auto")+","+L(routeKind)+","+L(request.accepts)+","+list(headers.map(L))+"⟩");
  defs.push("private def "+id+"A := authorize "+id+"U "+id+"C "+id+"R "+id+"S");
  checks(id+"A",reads,result,isWeb);
  if(!isWeb)return;
  let term;
  if(isMsg){
    defs.push("private def "+id+"O : MessageOptions := ⟨"+[L(searchBase),L(routeKind),L(ref),L(cfg.model),L(cfg.apiVersion),cfg.maxTokens,cfg.maxUses].join(",")+"⟩");
    term="(messages "+id+"U ("+id+'C "account") '+id+"O "+id+'S "public fixture query" false '+(!noSession)+" true "+late+")";
    check.observe("("+term+".journal == "+(audits.length?"some "+json(audits[0].data):"none")+")",true);
    if(audits.length)check.observe("WebRequestData.recordTag",audits[0].tag);
    term+=".sent";
  }else{
    const path="(apiRequest ."+mode+" "+L(billing)+" "+L(routeKind)+")";
    term="(apiOut (authorize "+id+"U "+id+"C "+path+" "+id+"S).outcome true "+json({public:true})+' [("x-extra",toJson "public")])';
  }
  assert.ok(sends.length<=1);
  const f=sends[0];
  const expected=f?"(some (⟨"+[L(f.url),L(f.method),L(f.redirect),json(f.headers),json(f.body)].join(",")+"⟩ : Http))":"none";
  check.observe("("+term+" == "+expected+")",true);
}
function checks(a,reads,result,web){
  check.observe("("+a+".reads.map (fun r => #[r.1,r.2])).toArray",reads);
  if(web)return;
  check.observe("outcomeTag "+a+".outcome",result.kind);
  if(result.headers)check.observe("(match "+a+".outcome with | .grant g => g.target.endpoint == "+L(result.endpoint)+
    " && objHeaders g.headers == "+json(result.headers)+" | _ => false)",true);
}
(async()=>{
  for(const mode of ["messages","search","fetch","auth"]){
    for(const c of [{},{route:"api-key",key:"  fixture-key  "},{route:"other",key:null},{token:null,key:null},
      {available:false},{token:"dsh_mock_fixture"},{issuer:"http://localhost"},{closed:true},{removing:true},
      {acct:alt,inference:alt},{keyBase:alt,route:"api-key"},{key:"bad key",route:"api-key"},{storeFail:true,route:"api-key"}])
      await scenario({mode,...c});
  }
  for(const c of [{replace:true,route:"api-key"},{late:true},{noSession:true},{searchBase:alt+"/custom"},
    {searchBase:"not a URL"},{route:"api-key",searchBase:base}])await scenario({mode:"messages",...c});
  for(const c of [{destination:{url:alt+"/v1"}},{destination:{path:"/v1/tools/search"}},{accepts:[]},
    {billing:"account",inference:alt},{billing:"api-key",headers:[]},{billing:"api-key",headers:["x-api-key","authorization","x-api-key"]},
    {acct:"bad",billing:"account"}])await scenario({mode:"auth",...c});
  const originalCount=count;
  for(const route of ["account","api-key"])for(const c of [{},{defaultConfig:true},{customModels:true},{listingBase:alt},{acct:alt,keyBase:alt},{key:null,token:null},
    {closed:true},{removing:true},{available:false},{key:"bad key"},{storeFail:true},{failHTTP:true},{aborted:true},{closedCache:true},
    {listingBase:alt,acct:alt,keyBase:alt,inference:alt}])await scenario({mode:"listing",route,...c});
  for(const route of ["account","api-key"])for(const c of [{},{key:null,token:null},{storeFail:true},{key:"bad key"},
    {closed:true},{available:false},{removing:true},{token:"dsh_mock_fixture"},{inference:alt},{issuer:"http://localhost"}])
    await scenario({mode:"file-upload",route,...c});
  await files.finish();
  await catalog.histories();
  await catalog.redirects();
  await catalog.refreshes();
  console.log("Model listing authorization and cache observations:",catalog.write());
  console.log("Recorded "+check.write()+" authorization, journal and HTTP observations across "+originalCount+" offline requests.");
})().catch(e=>{console.error(e);process.exitCode=1;});
