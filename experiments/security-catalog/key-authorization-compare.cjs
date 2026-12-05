// Pinned code uses synthetic launch layers, a private credential map and an in-memory fetch.
const assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,root);
const {literal:q,oracle} = require("./oracle.cjs");
require("./extract-key-authorization.cjs")(compiler,root,out);
const get = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
const keyTree = file("credentials/credentials/src/api-key.ts");
const auth = file("account/deepseek-auth/src/index.ts");
const api = file("credentials/credentials/src/index.ts");
const local = file("credentials/credentials-local/src/index.ts");
const env = file("util/launch-environment/src/index.ts");
const provider = file("web/web-search-deepseek/src/provider.ts");
const settings = file("web/web-search-deepseek/src/index.ts");
const normalizer = get(keyTree,["LEGAL_API_KEY","normalizeApiKey"]);
const launch = get(env,["DSH_LAUNCH_ENVIRONMENT_KEY","SOURCE_ORDER","lookupKey","createLaunchEnvironmentSnapshot","launchEnvironmentOf"],
  {process:{platform:"linux",env:{}}});
const refs = get(api,["resolveCredentialRef","credentialRefConfigured"],launch);
const Store = methods(local,["resolve","describe","inherited","dotenvFallback"],{...launch,...get(local,["maskCredential"])});
const defaults = get(auth,["OFFICIAL_BASE_URL","DEEPSEEK_API_KEY","unusableKey"],{credentialRef:k=>k});
const constants = get(provider,["DEEPSEEK_DEFAULT_BASE_URL","DEEPSEEK_DEFAULT_API_VERSION","DEEPSEEK_DEFAULT_MODEL",
  "DEEPSEEK_DEFAULT_MAX_TOKENS","DEEPSEEK_DEFAULT_MAX_USES","USER_AGENT"]);
class FixtureError extends Error {
  constructor(message,code){super(message);this.code=code;}
}
const helpers = get(provider,["requestSignal","resolveCredential","abortable","throwIfSearchAborted","isAbortError",
  "searchAborted","accountSignedOutError","searchEndpointError"],{WebError:FixtureError});
const {resolveOptions} = get(settings,["name","SEARCH_BASE_URL_ENV","resolveOptions"],{...constants,...launch,credentialRef:k=>k});
const defs = ["open KeyAuthorization Authorization WebEgress Lean",
  "private def j (s : String) := (Json.parse s).toOption.getD .null",
  'private def base (early : Bool) : Stores := ⟨fun _ => .absent,⟨false,false,false,"","",.absent⟩,fun _ => early⟩',
  'private def tag : Reply Issued → String | .grant g => g.target.kind | .failed c => c | .absent => "absent"'];
const checks = oracle(out,"KeyAuthorizationObservations","KeyAuthorization",defs);
const list = xs => "["+xs.join(",")+"]";
const units = s => list(Array.from(s,c=>c.codePointAt(0)));
const rows = obj => list(Object.entries(obj).map(([k,v])=>"("+q(k)+","+units(v)+")"));
const json = obj => "(j "+q(JSON.stringify(obj))+")";
const eq = (expr,expected) => checks.observe("("+expr+" == "+expected+")",true);
const space = [160,0x1680,...Array.from({length:11},(_,i)=>0x2000+i),0x2028,0x2029,0x202f,0x205f,0x3000,0xfeff];
for(const code of [...Array.from({length:128},(_,i)=>i),...space,0x85,0x180e,0x200b,0xd800,0xdc00,0x301,0x1f511]){
  const c = String.fromCodePoint(code);
  for(const raw of [c,c+"K"+c,"K"+c+"K"]){
    const v = normalizer.normalizeApiKey(raw);
    const term = v.ok ? "(.ok "+q(v.value)+")" : v.reason==="empty" ? ".invalid .blank" : ".invalid .illegal";
    eq("normalize "+units(raw),term);
  }
}
let index=0;
async function scenario(c){
  const id="ka"+index++, ref=c.defaultRef?defaults.DEEPSEEK_API_KEY:"SEARCH_KEY";
  const stored=c.stored===undefined?{}:{[ref]:c.stored};
  const layers=["process","project-env","user-env"].map((source,i)=>({source,values:c.env?.[i]===undefined?{}:{[ref]:c.env[i]}}));
  const snapshot=launch.createLaunchEnvironmentSnapshot(layers);
  const calls=[], controller=new AbortController(), searchSignal=new AbortController();
  const journal=[];
  const session={requestContext:()=>({provider:c.route}),append:(tag,data)=>{
    if(c.recordFail)throw new FixtureError("fixture append failed","RECORD");
    journal.push({tag,data});
    if(c.afterRecord)searchSignal.abort();
  }};
  const accountToken=c.accountToken;
  const accountService={resolveRequestCredential:async endpoint=>{
    calls.push(["account",endpoint]);
    return accountToken?{headers:{"x-dsh-auth-token":accountToken}}:undefined;
  }};
  const ctx={get:k=>k==="credentials"?(c.bare?undefined:store):k===launch.DSH_LAUNCH_ENVIRONMENT_KEY?snapshot:
    k==="agents"&&c.session?{currentInitiator:()=>({session})}:k==="deepseekAccount"&&c.route==="account"?accountService:undefined};
  const store=Object.assign(new Store(),{ctx,values:new Map(Object.entries(stored))});
  const original=store.resolve.bind(store), describe=store.describe.bind(store);
  let resolves=0, describes=0;
  store.resolve=async name=>{resolves++;if(c.fail)throw new FixtureError("fixture storage error","STORE");return original(name);};
  store.describe=async name=>{describes++;return describe(name);};
  const conn={baseURL:"https://fixture.invalid",reference:c.defaultRef?undefined:ref};
  const endpoint=(c.foreign?"https://other.invalid":conn.baseURL)+"/messages";
  const request={destination:{url:endpoint},connections:{"api-key":conn},consumer:"fixture",accepts:["api-key"],
    billing:"api-key",apiKeyHeaders:c.headers};
  const Auth=methods(auth,["authorize","order","candidate","candidates","apiKey","routeKind","unconnected","account"],{
    ...normalizer,...defaults,...refs,DeploymentError:FixtureError,DeepSeekAuthError:FixtureError,
    resolveCredentialRef:async(context,name)=>{
      calls.push(["api-key",name]);
      if(c.mutate){conn.reference="NEW";request.apiKeyHeaders=["x-api-key"];}
      if(c.midAbort)controller.abort(new FixtureError("fixture abort","ABORTED"));
      return refs.resolveCredentialRef(context,name);
    }
  });
  const service=Object.assign(new Auth(),{ctx,connections:new Map()});
  if(c.route==="account")service.connections.set("account",{route:"account",connection:()=>({baseURL:conn.baseURL})});
  ctx.deepseekAuth=service;
  defs.push("private def "+id+"S : Sources := ⟨id,"+
    list(layers.map(l=>"⟨"+q(l.source)+",none,"+rows(l.values)+"⟩"))+","+(c.bare?"none":"some "+rows(stored))+"⟩");
  defs.push("private def "+id+"F (r : String) : Option Fault := "+(c.fail?'if r = '+q(ref)+' then some ⟨"STORE","fixture storage error"⟩ else none':"none"));
  const s=id+"S", f=id+"F", checked=service.candidates(request)[0];
  if(checked){
    checks.observe("configured "+s+" "+q(ref),await checked.configured());
    assert.equal(resolves,0);
    assert.equal(describes,c.bare?0:1);
  }
  let statusTerm;
  try {
    const value=await refs.resolveCredentialRef(ctx,ref);
    if(value===undefined)statusTerm=".missing";
    else {
      const verdict=normalizer.normalizeApiKey(value);
      statusTerm=verdict.ok?".usable":verdict.reason==="empty"?".rejected .blank":".rejected .illegal";
    }
  }catch(e){
    if(!(e instanceof FixtureError))throw e;
    statusTerm="(.failed ⟨"+q(e.code)+","+q(e.message)+"⟩)";
  }
  eq("status (read "+s+" "+f+" "+q(ref)+")",statusTerm);
  if(c.early)controller.abort(new FixtureError("fixture abort","ABORTED"));
  let grant, failure;
  try{grant=await service.authorize(request,controller.signal);}catch(e){if(!(e instanceof FixtureError))throw e;failure=e;}
  const baseURL=conn.baseURL, kind='"api-key"';
  const urls=new Set([baseURL,endpoint]);
  defs.push("private def "+id+"U (s : String) : Option Url := "+[...urls].map(raw=>{
    const u=new URL(raw);
    return "if s = "+q(raw)+" then some ⟨"+[u.origin,u.username,u.password,u.hostname].map(q).join(",")+"⟩ else ";
  }).join("")+"none");
  const state="(stores "+s+" "+f+" (base "+Boolean(c.early)+"))";
  const headers=request.apiKeyHeaders?list(request.apiKeyHeaders.map(q)):"KeyAuthorizationData.defaultHeaders";
  const reference=c.defaultRef?"KeyAuthorizationData.defaultRef":q(ref);
  defs.push("private def "+id+"A := authorize "+id+"U (fun _ => some ⟨"+q(baseURL)+","+reference+"⟩) ⟨.absolute "+
    q(endpoint)+","+kind+',"",#["api-key"],'+headers+"⟩ "+state);
  checks.observe("("+id+"A.reads.map (fun p => #[p.1,p.2])).toArray",calls);
  checks.observe("tag "+id+"A.outcome",grant?.kind??failure?.code??"absent");
  if(grant){
    eq(id+"A.outcome","(.grant ⟨⟨"+[grant.kind,grant.endpoint,new URL(grant.endpoint).origin,grant.reference].map(q).join(",")+"⟩,"+
      list(Object.entries(grant.headers).map(([k,v])=>"("+q(k)+","+q(v)+")"))+"⟩)");
  }
  if(failure && failure.code!=="ABORTED"){
    eq('publicFailure "fixture" '+q(ref)+" (read "+s+" "+f+" "+q(ref)+")","(some ⟨"+q(failure.code)+","+q(failure.message)+"⟩)");
  }
  if(!c.search)return;
  const cfg={baseURL,apiKeyEnv:ref,model:"fixture-model",apiVersion:"v",maxUses:3,maxTokens:32};
  let http, searchError, authorization, authError;
  const authorize=service.authorize.bind(service);
  service.authorize=async(...args)=>{
    try{return authorization=await authorize(...args);}
    catch(e){authError=e;throw e;}
  };
  const Search=methods(provider,["search","authHeaders"],{...constants,...helpers,WebError:FixtureError,mapAnthropicResponse:()=>({}),
    fetch:async(url,init)=>{assert.equal(http,undefined);http={url,...init};return {ok:true,json:async()=>({content:[]})};}});
  calls.length=0;
  if(c.beforeSearch)searchSignal.abort();
  try{await Object.assign(new Search(),{resolveOptions:()=>resolveOptions(ctx,cfg)}).search({query:"fixture"},searchSignal.signal);}
  catch(e){if(!(e instanceof FixtureError))throw e;searchError=e;}
  const account=c.route==="account", lease=accountToken?'(.grant ⟨'+q(accountToken)+',⟨"https://issuer.invalid","","","issuer.invalid"⟩⟩)':".absent";
  const source=account?"(stores "+s+" "+f+" ⟨fun _ => .absent,⟨true,false,false,"+q(baseURL)+', "https://issuer.invalid",'+lease+"⟩,fun _ => false⟩)":state;
  const accountConnection=account?"(some ⟨"+q(baseURL)+',"DEEPSEEK_API_KEY"⟩)':"none";
  const options="(⟨"+[baseURL,c.route??"",ref,cfg.model,cfg.apiVersion].map(q).join(",")+",32,3⟩ : MessageOptions)";
  const run=id+"Search";
  defs.push("private def "+run+" := messages "+id+"U "+accountConnection+" "+options+" "+source+
    ' "fixture" '+[Boolean(c.beforeSearch),Boolean(c.session),!c.recordFail,Boolean(c.afterRecord)].join(" "));
  const expected=http?"(some (⟨"+[q(http.url),q(http.method),q(http.redirect),json(http.headers),json(JSON.parse(http.body))].join(",")+"⟩ : Http))":"none";
  eq(run+".sent",expected);
  assert.ok(journal.length<=1);
  eq(run+".journal",journal.length?"(some "+json(journal[0].data)+")":"none");
  if(journal.length)checks.observe("WebRequestData.recordTag",journal[0].tag);
  if(!c.beforeSearch){
    const attempt=id+"SearchAuth";
    defs.push("private def "+attempt+" := authorize "+id+"U (messageConnection "+options+" "+accountConnection+") (messageRequest "+options+") "+source);
    checks.observe("((authorizationView "+attempt+").reads.map (fun p => #[p.1,p.2])).toArray",calls);
    checks.observe("tag (authorizationView "+attempt+").outcome",authorization?.kind??authError?.code??"absent");
    if(authorization){
      checks.observe("(match (authorizationView "+attempt+").outcome with | .grant g => g.headers.map Prod.fst |>.toArray | _ => #[])",Object.keys(authorization.headers));
    }
  }
  if(c.beforeSearch)assert.deepEqual(calls,[]);
  return {run,public:{journal,request:http?{url:http.url,method:http.method,redirect:http.redirect,body:http.body}:undefined},
    reads:[...calls],header:http?.headers,searchError:searchError?.code};
}
(async()=>{
  const cases=[{stored:" managed ",env:["proc"],search:true},{bare:true,env:["","project","user"],search:true},
    {bare:true,env:[undefined," project ","user"],search:true},{env:[undefined,undefined," user "],search:true},
    {stored:"   ",search:true},{stored:"bad value",search:true},{search:true},{defaultRef:true,stored:" padded "},
    {stored:"v",headers:[]},{stored:"v",headers:["x-api-key","authorization","x-api-key"]},
    {stored:" old ",mutate:true},{stored:"key",early:true},{stored:"key",midAbort:true},
    {stored:"key",foreign:true},{stored:"file",env:["ambient"],fail:true},{stored:"",env:["env"]}];
  for(const c of cases)await scenario(c);
  // Each pair fixes public inputs and scheduling. Storage and key material may both change.
  const usable=[{stored:" first-key "},{bare:true,env:[undefined,"second-key"]}];
  const pairs=[
    [usable,{session:true}],
    [usable,{session:true,route:"account"}],
    [usable,{session:true,route:"account",accountToken:"fixture-account"}],
    [usable,{session:true,afterRecord:true}],
    [usable,{session:true,recordFail:true}],
    [usable,{session:true,beforeSearch:true}],
    [[{stored:"bad key"},{bare:true,env:["bad\nkey"]}],{session:true}],
    [[{stored:"   "},{bare:true,env:["\t"]}],{session:true}],
    [[{stored:"first",fail:true},{stored:"second",fail:true}],{session:true}],
    [[{},{bare:true,env:[""]}],{session:true}]
  ];
  for(const [inputs,schedule] of pairs){
    const left=await scenario({...inputs[0],...schedule,search:true});
    const right=await scenario({...inputs[1],...schedule,search:true});
    assert.deepEqual(left.public,right.public);
    assert.deepEqual(left.reads,right.reads);
    assert.equal(Boolean(left.public.request),inputs===usable&&!schedule.beforeSearch&&!schedule.afterRecord&&!schedule.recordFail);
    assert.equal(left.public.journal.length,Number(inputs===usable&&!schedule.beforeSearch&&!schedule.recordFail));
    if(schedule.route==="account")assert.deepEqual(left.reads.map(p=>p[0]),schedule.accountToken?["account"]:["account","api-key"]);
    assert.equal(left.searchError,right.searchError);
    if(left.header&&!schedule.accountToken)assert.notDeepEqual(left.header,right.header);
    eq("searchView "+left.run,"searchView "+right.run);
  }
  console.log("DSH key authorization source observations:",checks.write());
})().catch(e=>{console.error(e);process.exitCode=1;});
