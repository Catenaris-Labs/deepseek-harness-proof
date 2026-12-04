// A browser call, the gateway and the server response share an in-memory
// Fetch transport. Both strict and reflected descriptors come from DSH.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs");
let graph;
const {Account,Gateway,z,ui,utils,gatewayFns,descriptors,RemoteError}=require("./account-gateway-fixture.cjs")(compiler,dsh,g=>{graph=g;});
const {peer}=require("./event-source-fixture.cjs")(compiler,dsh);
const stateDescriptor=descriptors.find(d=>d.method==="getState"&&d.namespace==="account");
require("./extract-account-unary.cjs")(compiler,dsh,out,graph,stateDescriptor);
const api=file("client/connection/src/client/rpc.ts"),host=file("client/connection/src/rpc-host.ts");
const schema=file("client/connection/src/rpc-schema.ts");
const clientRequestSchema=load(declarations(schema,["rpcIdSchema","clientRequestSchema"]),"clientRequestSchema",{z});
const fetchHandler=load(declarations(host,["ENDPOINT_SEGMENT_PATTERN","endpointFromPath","rpcFetchHandler",
  "invalidEnvelopeResponse","errorResponse","fullResponse"]),"rpcFetchHandler",
  {clientRequestSchema,INVALID_REQUEST_RPC_ID:"invalid-request",brandString:v=>v});
const id='response-"id"',origin="https://platform.deepseek.com";
const createRpc=load(declarations(api,["CHANNEL_PATTERN","ENDPOINT_SEGMENT_PATTERN","isRecord","parseConnectionResponse","assertTarget","createWebConnectionRpc"]),
  "createWebConnectionRpc",{brandString:v=>v,randomUuid:()=>id});
const Browser=methods(ui,["invoke","prepareInvocation"],utils);
const audit=oracle(out,"AccountUnaryObservations","AccountUnary",["open AccountUnary AccountWire AccountWatch AccountIdentity AccountRoute Lean",
  'private def json (s : String) := (Json.parse s).toOption.getD .null']);
const opt=s=>s===undefined?"none":"(some "+L(s)+")";
const list=xs=>"["+xs.map(L).join(",")+"]";
async function run(strict,kind,token,phase,control){
  const p=new Account(),g=new Gateway(),owner=peer("owner");
  let slot=".absent",io='(.ordinary "unused")',record,error,attempt="none",keys=[];
  if(kind==="grant"||kind==="invalid"){
    const ver=kind==="grant"?1:2;
    record={kind:"grant",payload:{version:ver,issuer:origin,token}};
    slot='(.entry ⟨"grant",some '+ver+',some '+L(token)+',some '+L(origin)+'⟩)';
  }else if(kind==="io"){
    error=new Error('offline "store"');slot=".failed";io="(.ordinary "+L(error.message)+")";
  }else if(kind==="remote"){
    error=new RemoteError("store/unavailable","busy",{context:"public"});slot=".failed";
    io='(.remote "store/unavailable" "busy" (object [("context",str "public")]))';
  }
  if(phase){
    const info={id:"attempt-α",phase};if(phase==="waiting-browser")Object.assign(info,{authorizeUrl:origin+"/authorize",expiresAt:17.25});
    p.attempt={view:info,clientHeaders:{privateValue:token}};keys=Object.keys(info);
    attempt="(some ⟨"+[L(info.id),L(phase),opt(info.authorizeUrl),opt(info.expiresAt===undefined?undefined:String(info.expiresAt)),"none"].join(",")+"⟩)";
  }
  p.origin=origin;p.ctx={credentials:{async readRecord(){if(error)throw error;return record;}}};
  p.typertRemote={service:p,serviceKey:"deepseekAccount",namespace:"account"};
  function service(k){assert.equal(k,"deepseekAccount");return p;}
  g.ctx={reflect:{props:{deepseekAccount:{type:"service"}}},get:service,
    typert:{local:{get:ep=>strict&&ep==="account/getState"?stateDescriptor:undefined,hasSeen:()=>false},lookups:{definitions:()=>[]}},
    extend({invocation}){assert.equal(invocation.peer,owner);assert.equal(invocation.request.method,"getState");return {get:service};}};
  const descriptor=g.resolveDescriptor("account","getState","account/getState");
  assert.equal(descriptor.result.mode,strict?"strict":"src-json");
  const actual=control==="mismatch"?id+"x":id,live=control!=="abort",mounted=control!=="withdraw";
  const mount={active:true,abort:new AbortController()},browser=new Browser();
  let body;
  const handler=fetchHandler("/api",g.dispatchRpc.bind(g));
  const transport=createRpc(async (route,init)=>{
    assert.equal(route,"api/account/getState");assert.equal(init.method,"POST");
    const input=JSON.parse(init.body);assert.equal(input.rpcId,id);assert.equal(input.method,"account/getState");
    // A mismatch pairs the caller with a valid server response to another request.
    const request=new Request("http://localhost/"+route,{...init,
      body:control==="mismatch"?JSON.stringify({...input,rpcId:actual}):init.body});
    const response=await handler.fetch(request,owner);
    assert.equal(response.status,200);assert.equal(response.headers.get("content-type"),"application/json");
    body=await response.clone().text();
    if(!live)mount.abort.abort(new Error("caller cancelled"));
    mount.active=mounted;return response;
  });
  browser.ownerCtx={get:k=>{assert.equal(k,"connection");return {rpc:transport};}};
  const result=await browser.invoke(descriptor,undefined,mount,{},[]);
  assert.equal(typeof body,"string");
  const term="(request "+strict+" "+list(keys)+" "+slot+" "+attempt+" "+L(actual)+" "+io+")";
  audit.observe("("+term+".map Output.text).getD \"missing\"",body);
  const observed=result.ok?"some (json "+L(JSON.stringify(result.value))+")":"none";
  audit.observe("("+term+".bind (fun o => browserValue o.value "+L(id)+" "+live+" "+mounted+" "+live+")) == "+observed,true);
  const wire=JSON.parse(body);
  if(wire.result.ok)assert.ok(stateDescriptor.result.create().safeParse(wire.result.value).success);
  const landed=!result.ok&&control==="ok";
  const reason=landed?{code:result.error.code,message:result.error.message,details:result.error.details}:undefined;
  const received=landed?"some (json "+L(JSON.stringify(reason))+")":"none";
  audit.observe("("+term+".bind (fun o => browserReason o.value "+L(id)+" "+live+" "+mounted+" "+live+")) == "+received,true);
  if(landed){
    assert.ok(result.error instanceof RemoteError);
    assert.deepEqual(wire.result.error,{code:result.error.code,message:result.error.message,details:result.error.details});
  }
  if(control!=="ok")assert.equal(result.ok,false);
  return [body,result.ok?result.value:[result.error.code,result.error.message,result.error.details]];
}
async function main(){
  const schema=stateDescriptor.result.create(),links={usageUrl:"/usage",topUpUrl:"/top_up"};
  assert.ok(schema.safeParse({status:"signed-out",attempt:null,links}).success);
  assert.equal(schema.safeParse({status:"other",attempt:null,links}).success,false);
  assert.equal(schema.safeParse({status:"signed-out",links,attempt:{id:"a",phase:"other"}}).success,false);
  const binary=gatewayFns.encodeRpcResult({a:{payload:new Uint8Array([1,2])},b:new Uint8Array(0)},{mode:"src-json"});
  const sample='(collect [("a",collect [("payload",binaryLeaf)]),("b",binaryLeaf)])';
  audit.observe(sample+".payload.value == json "+L(JSON.stringify(binary.value)),true);
  audit.observe("("+sample+".attachments.map List.toArray).toArray",binary.attachments.map(a=>a.path));
  assert.deepEqual(binary.attachments.map(a=>[...a.bytes]),[[1,2],[]]);
  for(const strict of [false,true])for(const kind of ["grant","absent","invalid","io","remote"]){
    for(const phase of [undefined,"waiting-browser","succeeded"])for(const control of ["ok","mismatch","withdraw","abort"]){
      const a=await run(strict,kind,"account-token-a",phase,control);
      assert.deepEqual(a,await run(strict,kind,"account-token-b",phase,control));
    }
  }
  console.log("Recorded "+audit.write()+" unary account HTTP and browser observations.");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
