// Exercise the fixed Host gateway, strict Typert descriptors, reflected class
// markers, Web RPC handler, agent lookup configuration and settlement service.
const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal:q}=require("./oracle.cjs");
const {Gateway,z,ui,utils,Remote,TypertGatewayError,RemoteError}=require("./gateway-runtime-fixture.cjs")(compiler,root);
const {Policy}=require("./gateway-fixture.cjs")(compiler,root);
const profile=require("./policy-profile.cjs")(compiler,root);
assert.ok(profile.mounts.has("@deepseek-ai/dsh-cordis-host-runner"));
assert.deepEqual(profile.reachable,[]);
let clientInvoke;
const descriptors=require("./cordis-gateway-descriptor.cjs")(root,out,false,d=>{clientInvoke=d;});
const source=file("extensions/cordis-host-runner/src/index.ts");
const cls=source.statements.find(n=>n.name?.text==="DynamicCordisRunnerService");
const members=cls.members.filter(ts.isMethodDeclaration).map(m=>m.getText()).join("\n");
const js=ts.transpileModule("class Runner {"+members+"}",{compilerOptions:{
  target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS,experimentalDecorators:false}}).outputText;
const Runner=Function("Remote","missingFor",js+"\nreturn Runner")(Remote,load(declarations(source,["missingFor"]),"missingFor"));
const regFile=file("extensions/cordis-host-runner/src/registry.ts");
const Registry=load(declarations(regFile,["DynamicCordisRegistry"]),"DynamicCordisRegistry");
const AgentService=methods(file("api/session-controller/src/agent.ts"),["initialize"],{});
const schema=file("client/connection/src/rpc-schema.ts");
const clientRequestSchema=load(declarations(schema,["rpcIdSchema","clientRequestSchema"]),"clientRequestSchema",{z});
const rpc=file("client/connection/src/rpc-host.ts");
const fetchHandler=load(declarations(rpc,["ENDPOINT_SEGMENT_PATTERN","endpointFromPath","rpcFetchHandler","invalidEnvelopeResponse","errorResponse","fullResponse"]),
  "rpcFetchHandler",{clientRequestSchema,INVALID_REQUEST_RPC_ID:"invalid",brandString:x=>x});
const namespace="dynamicCordisRunner";
const defs=[
  "open Lean HarnessSecurity.GeneratedCordisGateway HarnessSecurity.CordisGateway",
  'private def readJson (s : String) := (Json.parse s).toOption.getD .null',
  'private def tables (owner : Bool) : HttpRouting.Tables := ⟨fun _ _ => none,true,fun _ => true,fun _ => true,fun _ => true,fun _ => if owner then "owner" else "member",fun _ => true⟩',
  'private def access (live : Bool) : HttpRouting.Access := ⟨fun _ => live,fun _ => none,fun _ _ => [],fun _ _ => true,fun _ _ _ _ => none⟩',
  'private def lookupHost (ok : Bool) : GatewayApply.Host := ⟨1,fun _ => none,fun _ => some ⟨"agentId",1,fun j => if ok && j == some (.str "session") then some 17 else none⟩, fun _ k => some ⟨true,true,k,true,"dynamicCordisRunner"⟩, fun _ _ => 1,fun _ _ _ _ => some 1,fun _ _ => some 1⟩',
  'private def run (op : Op) (strict owner live provider withdrawn : Bool) (raw : Json) := Id.run do',
  '  let d := if strict then stockDefinition 1 op else reflected CordisJson.decode 1 op',
  '  let row : DescriptorRegistry.Descriptor GatewayApply.Definition := ⟨action op,"id",d,true⟩',
  '  let base := if strict || withdrawn then DescriptorRegistry.step {} (.register 0 [row]) else {}',
  '  let reg := if withdrawn then DescriptorRegistry.step base (.withdraw 0 [row]) else base',
  '  return enter ⟨reg,fun _ => some d,tables owner,access live,lookupHost provider⟩ op 4 raw',
  'private def seenArg : GatewayApply.Arg → Json | .missing => .str "undefined" | .resolved _ => .str "agent-object" | .signal _ => .str "signal" | .json j => j',
  'private def packetView (p : GatewayApply.Prepared) := Json.arr ((p.args.map seenArg).toArray)'
];
const audit=oracle(out,"CordisGatewayObservations","CordisGateway",defs);
const registryFixture='private def registry : CordisInvoke.Registry := fun key => if key == "plugin" then some (some ⟨"run",fun name => if name == "fixture" then some 1 else none⟩) else none';
const handlers=oracle(out,"CordisInvokeHttpObservations","CordisInvoke",[...defs,registryFixture]);
const clientCalls=require("./cordis-client-call-compare.cjs")(compiler,root,out,ui,utils,clientInvoke,defs,registryFixture);
const samples={
  agentId:"session",pluginId:"plugin",packageId:"pkg",pluginRunId:"run",mode:"update",requestId:"ticket",
  approveFutureVersions:true,method:"fixture",args:{values:["one",true,null]},providers:[{id:"p",description:"desc",methods:[
    {name:"m",description:"method",inputSchema:{type:"string"},outputSchema:{type:"string"}}]}]
};
function argumentsFor(d) {
  const result={};
  for(const p of d.parameters) {
    if(p.wire==="failure")result[p.wire]=d.method==="reportRenderFailure"?{slot:"s",message:"m",abdicated:false}:{message:"m"};
    else if(p.wire==="resolution")result.resolution=d.method==="resolveInspectQuery"?{ok:true,data:["fixture"]}:
      {ok:true,pluginRunId:"run",waitingFor:["ready"],extra:"removed by strict codec"};
    else {assert.ok(Object.hasOwn(samples,p.wire));result[p.wire]=samples[p.wire];}
  }
  return result;
}
async function scenario(d,strict,owner,flag,args,wireText) {
  const isSettle=d.method==="resolveRequestRun";
  const runner=new Runner(), g=new Gateway(), pol=new Policy(), selected=[];
  runner.registry=new Registry();
  const plugin={pluginId:"plugin",run:{packageId:"pkg",pluginRunId:"run",startedForRequest:"ticket",handlerDisposers:[]},
    currentPackageId:"old",latestRun:{pluginRunId:"run",host:{status:"running"}}};
  const invoked=[];
  if(flag==="handler" || flag==="browser") {
    plugin.run.handlers=new Map([["fixture",async payload=>{invoked.push(payload);return null;}]]);
  }
  runner.registry.add(plugin);
  runner.registry.armRequest("ticket",{pluginId:"plugin",packageId:"pkg",mode:"run",pluginRunId:"run",requiresApproval:true});
  runner.ctx={emit:()=>{}};runner.rootCtx={get:()=>undefined};
  runner.typertRemote={service:runner,serviceKey:namespace,namespace};
  const agent={id:"session"}, controller=new AbortController();
  if(flag==="closed")controller.abort();
  const p={principal:{kind:owner?"owner":"member"},signal:controller.signal};
  const provider=flag!=="missing-agent",withdrawn=flag==="withdrawn";
  let lookups=0;
  pol.policies=new Map(profile.reachable);
  let resolveAgent;
  const binder=new AgentService();
  binder.resolveAgent=async id=>{lookups++;return provider && id===agent.id?{agent}:{error:new Error("agent unavailable")};};
  binder.ctx={typert:{lookups:{configure:(k,f)=>{if(k==="agent")resolveAgent=f;}},contexts:{configureHost:()=>{}}}};
  binder.initialize();
  const lookup={key:"agent",parameter:"agent",wire:"agentId",wireTypeSymbol:"@deepseek-ai/dsh-session/types#SessionId",resource:"session",resolve:resolveAgent};
  const views={};
  views[d.method]=async function(...xs){
    selected.push(xs.map(v=>v===agent?"agent-object":v===undefined?"undefined":v));
    if(flag==="handler" || flag==="browser")return runner.invoke(...xs);
    if(isSettle && flag==="commit")return runner.resolveRequestRun(...xs);
    return undefined;
  };
  g.ctx={reflect:{props:{[namespace]:{type:"service"}}},get:()=>runner,
    extend:({invocation})=>{assert.equal(invocation.peer,p);return {get:()=>views};},
    remoteAccess:pol,typert:{local:{get:()=>strict&&!withdrawn?d:undefined,hasSeen:()=>strict||withdrawn},
      resources:{entries:()=>[]},lookups:{definitions:()=>[lookup],get:()=>lookup}}};
  const endpoint=namespace+"/"+d.method;
  if (!strict && owner && flag === "normal") {
    const fallback = g.resolveDescriptor(namespace, d.method, endpoint);
    assert.deepEqual(fallback.invocation, {kind: "direct"});
    for (const field of ["service", "namespace", "method", "implementation", "mode", "cancellation"]) {
      assert.equal(fallback[field], d[field], endpoint + " " + field);
    }
    const signature = p => [p.wire, p.source, p.lookup, p.acceptsUndefined === true];
    assert.deepEqual(fallback.parameters.map(signature), d.parameters.map(signature));
    assert.ok(fallback.parameters.every(p => p.codec.mode === "src-json"));
  }
  if(flag==="browser"){
    const handler=fetchHandler("/api",g.dispatchRpc.bind(g));
    await clientCalls.compare(owner,request=>handler.fetch(request,p),invoked);
    return;
  }
  const req={namespace,method:d.method,args,peer:p,signal:new AbortController().signal};
  if(flag==="commit" || flag==="handler") {
    const handler=fetchHandler("/api",g.dispatchRpc.bind(g));
    const response=await handler.fetch(new Request("http://fixture.invalid/api/"+endpoint,{method:"POST",headers:{"content-type":"application/json"},
      body:JSON.stringify({type:"client-request",rpcId:"fixture",method:endpoint,payload:{args}})}),p);
    const body=await response.json();
    assert.equal(body.result.ok,owner);
    if(owner && flag==="commit")assert.equal(body.result.value.accepted,true);
    if(owner && flag==="handler")assert.equal(body.result.value.ok,invoked.length===1);
  }else{
    try {
      const ready=await g.prepareInvocation(req,new AbortController());
      await g.invokePrepared(ready);
    }catch(e){if(!(e instanceof TypertGatewayError) && !(e instanceof RemoteError))throw e;}
  }
  if(!owner || withdrawn)assert.equal(lookups,0);
  const term="run ."+d.method+" "+[strict,owner,flag!=="closed",provider,withdrawn].join(" ")+" (readJson "+q(wireText ?? JSON.stringify(args))+")";
  audit.observe("("+term+").map packetView == "+(selected.length?"some (readJson "+q(JSON.stringify(selected[0]))+")":"none"),true);
  if(flag==="handler"){
    assert.ok(invoked.length<=1);
    const expected=invoked.length?"some (readJson "+q(JSON.stringify(invoked[0]))+")":"none";
    handlers.observe("(("+term+").bind (CordisInvoke.fromPacket registry)).map (fun c => c.payload) == "+expected,true);
  }
  if(flag==="commit"){
    const inputs='(fun k => if k = "ticket" then some ⟨"plugin","pkg","run","run",true⟩ else none) (fun k => if k = "plugin" then some ⟨⟨"run","pkg"⟩,some "ticket"⟩ else none)';
    audit.observe("(("+term+").bind (settle "+inputs+")).isSome",!runner.registry.peekRequest("ticket"));
    assert.equal(plugin.currentPackageId,owner?"pkg":"old");
  }
}
(async()=>{
  for(const d of descriptors) for(const strict of [true,false]) {
    const args=argumentsFor(d);
    for(const owner of [true,false]) await scenario(d,strict,owner,"normal",args);
    for(const flag of ["closed","withdrawn"])await scenario(d,strict,true,flag,args);
    if(d.parameters.some(p=>p.source==="lookup"))await scenario(d,strict,true,"missing-agent",args);
    await scenario(d,strict,true,"extra",{...args,unlisted:true});
    for(const p of d.parameters){
      const partial={...args};delete partial[p.wire];
      await scenario(d,strict,true,"missing",partial);
      await scenario(d,strict,true,"wrong",{...args,[p.wire]:99});
    }
    if(d.method==="invoke"){
      if(strict)for(const owner of [true,false])await scenario(d,true,owner,"browser",args);
      const payload=JSON.parse('{"nested":[{"__proto__":0,"visible":1}]}');
      for(const owner of [true,false])for(const changes of [{},{pluginId:"other"},{pluginRunId:"old"},{method:"absent"}]){
        await scenario(d,strict,owner,"handler",{...args,args:payload,...changes});
      }
    }
    if(d.method==="resolveRequestRun"){
      for(const owner of [true,false])await scenario(d,strict,owner,"commit",args);
      for(const r of [{ok:false,reason:"rejected"},{ok:false,reason:"client-half-failed",startedHere:false},
          {ok:true,pluginRunId:"run",waitingFor:[false]},{ok:"true",pluginRunId:"run"}])await scenario(d,strict,true,"resolution",{...args,resolution:r});
    }
    if (["invoke","resolveInspectQuery","syncInspectManifest"].includes(d.method)) {
      if (strict) {
        const makeWire = value => {
          if (d.method === "invoke") return {...args,args:value};
          if (d.method === "resolveInspectQuery") return {...args,resolution:{ok:true,data:value}};
          const manifest = structuredClone(args);
          manifest.providers[0].methods[0].inputSchema = value;
          return manifest;
        };
        // Preserve the original token through JS parsing and the Lean fixture.
        for (const token of ["1e309", "9007199254740993"]) {
          const wire = JSON.stringify(makeWire(["NUMERIC_TOKEN"])).replace('"NUMERIC_TOKEN"', token);
          await scenario(d,strict,true,"numeric",JSON.parse(wire),wire);
        }
      }
      const nested = JSON.parse('[{"nested":[{"__proto__":1,"ordinary":null}],"constructor":2,"":true},[]]');
      if (d.method === "invoke") await scenario(d,strict,true,"recursive",{...args,args:nested});
      if (d.method === "resolveInspectQuery") await scenario(d,strict,true,"recursive",{...args,resolution:{ok:true,data:nested}});
      if (d.method === "syncInspectManifest") {
        const manifest = structuredClone(args);
        manifest.providers[0].methods[0].inputSchema = nested;
        manifest.providers[0].methods[0].outputSchema = {output:nested};
        await scenario(d,strict,true,"recursive",manifest);
      }
    }
    if(d.method==="runHostHalf")await scenario(d,strict,true,"direct",{...args,requestId:null});
  }
  // JSON.stringify would turn an overflow into null. Retain the input decimal
  // text for Lean and pass the JS parser's actual value to the generated codec.
  const codec = descriptors.find(d => d.method === "invoke").parameters.find(p => p.wire === "args").codec.create();
  const threshold = (2n ** 1024n) - (2n ** 970n);
  for (const wire of [
    "null","false",'""',"[]","{}", "0","-1.25","1.7976931348623157e308","5e-324",
    "1e309","-1e309", String(threshold), String(-threshold), String(threshold-1n), String(1n-threshold),
    "9007199254740993","-2e-500","0.100000000000000005", "[0,1e309]",
    '{"nested":[{"n":-1e309}]}','{"__proto__":1e309,"kept":3}',
    '{"a":[{"__proto__":0,"constructor":2}],"toString":true}', '{"0":[],"":null}'
  ]) {
    const parsed = codec.safeParse(JSON.parse(wire));
    const actual = parsed.success ? "some (readJson "+q(JSON.stringify(parsed.data))+")" : "none";
    audit.observe("CordisJson.decode (readJson "+q(wire)+") == "+actual,true);
  }
  console.log("Cordis browser calls:",clientCalls.write(),"source comparisons");
  console.log("Cordis HTTP to Host handler:",handlers.write(),"source comparisons");
  console.log("Cordis gateway:",audit.write(),"source comparisons for",descriptors.length,"methods");
})().catch(e=>{console.error(e);process.exitCode=1;});
