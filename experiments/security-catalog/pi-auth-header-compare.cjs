// Observe the SDK's final request after ModelRuntime prepares its headers.
// The injected fetch records the request locally; all credentials are fixtures.
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,root);
const {literal,oracle} = require("./oracle.cjs");
const dep = require("./pi-transport-dependency.cjs");
require(dep(root,"undici")).install();
const {OpenAI} = require(dep(root,"openai"));
for(const k of Object.keys(process.env)) if(k.startsWith("OPENAI_")) delete process.env[k];
const get=(t,n,env={})=>load(declarations(t,n),"({"+n.join(",")+"})",env);
const runtime=file("coding-agent/src/core/model-runtime.ts");
const sdk=file("coding-agent/src/core/sdk.ts");
const api=file("ai/src/api/openai-responses.ts");
const ref={};
const {buildRequestOptions}=get(sdk,["buildRequestOptions"],{extensionRunnerRef:ref,getClientIdentity:()=>undefined,
  settingsManager:{getProviderRetrySettings:()=>({}),getHttpIdleTimeoutMs:()=>30000,getWebSocketConnectTimeoutMs:()=>30000}});
const {getClientApiKey}=get(api,["hasHeader","getClientApiKey"]);
const header=n=>literal(n);
const opt=v=>v==null?"none":"(some "+header(v)+")";
const rows=object=>"["+Object.entries(object??{}).map(([k,v])=>"("+header(k)+","+opt(v)+")").join(",")+"]";
const quote=s=>"("+s.split("\n").map(literal).join(' ++ "\\n" ++ ')+")";
const label=v=>v==null?"<absent>":v;
const check=oracle(out,"PiAuthHeaderObservations","PiAuthHeaders",[`
open PiAuthHeaders
def fixture (session resolved request identity model affinity : Rows) (raw : String) (a b : Option String) : Input :=
  ⟨["builtin:llama.cpp","builtin:codemode","builtin:tool-search","builtin:mcp"],fun _ => true,
    fun _ => [("changed",none)],session,resolved,request,identity,model,affinity,raw,a,b⟩
def preparedFields (i : Input) := ((inputs i).map (fun r => #[r.1,r.2.getD "<null>"])).toArray
def onWire (i : Input) := (wire i).toList.toArray.map (fun v => v.getD "<absent>")
`]);
async function sample(stock,c) {
  const {session={},auth={},request={},identity={},modelHeaders={},raw="",key,stored}=c;
  const Runtime=methods(runtime,["prepareRequest"],{...get(runtime,["mergeHeaders"]),getOpenCodeSessionHeaders:()=>session});
  const rt=Object.assign(new Runtime(),{models:{getProvider:()=>({})},getAuth:async()=>({auth:{headers:auth,apiKey:stored}})});
  ref.current=stock.runner;
  const options=buildRequestOptions({apiKey:key,headers:request});
  // Header transforms capture the runner at option construction.
  ref.current={hasHandlers:()=>{throw Error("looked up a later runner");}};
  const model={provider:"openai",baseUrl:"https://api.openai.com/v1",headers:modelHeaders};
  const prepared=await rt.prepareRequest(model,options);
  const hs=prepared.options.headers;
  assert.ok(!Object.hasOwn(prepared.options,"transformHeaders"));
  const {createClient}=get(api,["createClient"],{OpenAI,getCompat:()=>({sessionAffinityFormat:"openai"}),
    getIdentityHeaders:()=>identity});
  const sent=[];let selected;
  if(raw) process.env.OPENAI_CUSTOM_HEADERS=raw; else delete process.env.OPENAI_CUSTOM_HEADERS;
  try {
    selected=getClientApiKey(model.provider,prepared.options.apiKey,hs);
    const fetch=async (url,init)=>{
      assert.equal(String(url),"https://api.openai.com/v1/responses");
      sent.push(label(new Headers(init.headers).get("authorization")));
      return new Response("{}",{headers:{"content-type":"application/json"}});
    };
    const client=createClient(model,{messages:[]},selected,hs,undefined,fetch,"fixture-id");
    await client.responses.create({model:"fixture",input:[]},{maxRetries:0});
  } catch(err) {
    assert.ok(err.message.includes("No API key for provider") || err.message.includes("Could not resolve authentication method"),
      String(err));
    assert.deepEqual(sent,[]);
  }
  const args=[session,auth,request,identity,modelHeaders,{"session-id":"fixture-id","x-client-request-id":"fixture-id"}].map(rows);
  const term="(fixture "+[...args,quote(raw),opt(key),opt(stored)].join(" ")+")";
  check.observe("preparedFields "+term,Object.entries(hs).map(([k,v])=>[k,v===null?"<null>":v]));
  check.observe("(candidate "+term+').getD "<absent>"',label(selected));
  check.observe("onWire "+term,sent);
}
(async()=>{
  const stock=await require("./pi-builtin-hook-fixture.cjs")(compiler,root).initialize([],[],true);
  const common={session:{"x-opencode-session":"s"},auth:{"X-Model":"first","x-model":"second"},
    modelHeaders:{"x-model":"model"},identity:{"User-Agent":"fixture"}};
  for(const stored of [undefined,"stored-fixture"])for(const key of [undefined,"","sk-explicit"]){
    for(const request of [{},{"Authorization":"request"},{"AUTHORIZATION":null},{"Authorization":" "},
      {"api-key":"secondary","Authorization":""},{"api-key":null,"authorization":""},
      {"cf-aig-authorization":"gateway"},{"x-model":"third","X-MODEL":null}]){
      await sample(stock,{...common,request,key,stored});
    }
  }
  for(const modelHeaders of [{Authorization:"model",authorization:"lower"},
    {authorization:"lower",Authorization:"model"},{AUTHORIZATION:null},{}]){
    for(const request of [{Authorization:"replacement"},{AUTHORIZATION:"late"},{authorization:null},{}]){
      for(const raw of ["","Unused line\n Authorization : env:one \nauthorization: env-two\nAuthorization: env-three"]){
        await sample(stock,{...common,auth:{Authorization:"resolved"},modelHeaders,request,raw,stored:"sk-synthetic"});
      }
    }
  }
  for(const raw of ["Authorization: env-token","authorization:","api-key: secondary\nauthorization:",
    "Authorization: first\nAUTHORIZATION: last\nAuthorization: changed:in-place"]){
    for(const args of [{stored:"sk-store"}, {request:{"cf-aig-authorization":"gateway"}},
      {stored:"sk-store",modelHeaders:{"Authorization":null}}, {}]) await sample(stock,{raw,...args});
  }
  console.log("Pi runtime to SDK Authorization: "+check.write()+" differential observations");
})().catch(e=>{console.error(e);process.exitCode=1;});
