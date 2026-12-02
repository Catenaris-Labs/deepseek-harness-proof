// Run the registered prefix handler, its real HTTP bridge, route selection,
// Zod schema and ordinary gateway decoding. No server or tool is started.
const assert = require("node:assert/strict");
const path = require("node:path");
const {createRequire} = require("node:module");
const {Readable} = require("node:stream");
const {EventEmitter} = require("node:events");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle} = require("./oracle.cjs");
const lookup = createRequire(path.resolve(dsh,"packages/client/connection/package.json"));
const zod = process.env.DSH_ZOD_ROOT || "zod";
assert.equal(lookup(path.join(zod,"package.json")).version,"4.6.6","use the DSH lockfile version");
const schema = file("client/connection/src/rpc-schema.ts");
const clientRequestSchema = load(declarations(schema,["rpcIdSchema","clientRequestSchema"]),"clientRequestSchema",{z:lookup(zod).z});
const rpc = file("client/connection/src/rpc-host.ts"), gateway = file("api/gateway/src/index.ts");
const rpcHelpers = load(declarations(rpc,["ENDPOINT_SEGMENT_PATTERN","endpointFromPath","rpcFetchHandler",
  "invalidEnvelopeResponse","errorResponse","fullResponse"]),"{endpointFromPath,rpcFetchHandler}",
  {clientRequestSchema,INVALID_REQUEST_RPC_ID:"invalid-request",brandString:v=>v});
const Routes = methods(rpc,["createSharedFetchHandler","registerInterceptor"],{...rpcHelpers,API_PATH:"/api"});
const request = load(declarations(gateway,["remoteRequest","assertPeerLive","isPlainObject","isObject"]),"remoteRequest",{TypertGatewayError:Error});
const accessSource=file("api/gateway/src/access.ts");
const {Policy}=require("./gateway-fixture.cjs")(compiler,dsh);
const helpers=load(declarations(gateway,["assertPeerLive","isPlainObject","isObject","assertJsonValue","assertExactArguments","decode","validateArguments","endpointOf"]),
  "{assertPeerLive,isPlainObject,isObject,assertExactArguments,validateArguments,endpointOf}",{TypertGatewayError:Error});
const prepare=methods(gateway,["prepareInvocation"],{...helpers,RemoteError:Error,
  callResources:load(declarations(accessSource,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources")}).prototype.prepareInvocation;
const web=file("host/webserver/src/index.ts");
const webHandle=only(web,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="handle"&&n.initializer?.getText().includes("this.responderFor"));
const http=load("function install(){return "+webHandle.initializer.getText()+"}","install");
const Host=methods(web,["authPolicy","authorize"]);
const authSource=file("client/connection/src/authentication.ts");
const Registry=methods(authSource,["authenticate"]);
const hook=only(rpc,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0]?.text==="webserver/authorize");
const makeHook=load("function install(){return "+hook.arguments[1].getText()+"}","install");
const special = decl(file("api/gateway/src/stream-protocol.ts"),"REMOTE_EVENT_RESULT_ENDPOINT").initializer.text;
const Gateway = methods(gateway,["claimsEndpoint","dispatchRpc","invokeRpc"],{remoteRequest:request,
  REMOTE_EVENT_RESULT_ENDPOINT:special,rpcFailure:()=>({ok:false,error:{}}),encodeRpcResult:value=>({ok:true,value})});
const reg = only(gateway,n=>ts.isCallExpression(n)&&n.expression.getText()==="connectionCtx.connection.rpc.intercept");
const wireGateway = load("function install(connectionCtx){"+reg.getText()+"}","install");
const bridge=load(declarations(file("client/connection/src/http-bridge.ts"),["bridge"]),"bridge",{Readable});
const mount=decl(file("client/connection/src/index.ts"),"route").initializer;
const installRoute=load("function mount(webCtx,fetchHandler,maxRequestBodyBytes){return ("+mount.getText()+")}","mount",{API_PATH:"/api",bridge});
const defs=["open HttpRouting Lean",
  'private def json (s : String) := (Json.parse s).toOption.getD Json.null',
  'private def target : Option Target → Json | none => Json.null | some (.exact id) => toJson [toJson "exact",toJson id] | some (.reply p v) => toJson [toJson "reply",toJson p,v] | some (.ordinary p e a) => toJson [toJson "ordinary",toJson p,toJson e,a]'];
defs.push('private def webSample (p : Peer) (trusted missing : Bool) := HostAdmission.delivery true false false (HostAdmission.authorize "required" trusted {} [⟨true,if missing then .absent else .returned p false,{},true⟩] (fun _ => false))',
  'private def params : List Param := ["limit","page","tags"].map (fun k => ⟨k,"json","src-json",false,fun v => some (some v)⟩) ++ [⟨"filter","json","strict",true,fun v => match (v.getObjVal? "scope").toOption with | some j => some (some (Json.mkObj [("scope",j)])) | none => none⟩]',
  'private def accessView (p : Peer) (grant conditional : Bool) : Access := {liveAtPrepare := fun _ => true, descriptor := fun ep => some ⟨ep,none,params⟩, resources := fun _ _ => [], available := fun _ _ => true, bindings := fun actual d _ _ => if p == actual && grant then some [⟨"global","",#["catalog/list"],conditional,false,if valueAt d.validated "filter" == some (some (Json.mkObj [("scope",toJson "public")])) then "allow" else "deny"⟩] else some []}');
const check=oracle(out,"HttpRoutingObservations","HttpRouting",defs);
const routeName="catalog/list", ordinaryPath="/api/"+routeName;
const scenarios=[{}, {grant:false},{args:{filter:{scope:"public",note:"fixture"}},conditional:true},
  {args:{filter:{scope:"local"}},conditional:true},{args:{filter:{}},conditional:true},{args:{unused:"extra"}},{trusted:false}, {args:{page:2,tags:["draft",null]}},{exact:true},{exact:true,initial:"streaming"},
  {exact:true,change:"remove"},{change:"add"},{exact:true,change:"replace"},
  {exact:true,exactMethod:"GET"},{method:"PUT"},{media:"text/plain"},{media:"Application/JSON ; charset=utf-8"},
  {methodName:"catalog/summary"},{path:"/api/catalog/summary",methodName:"catalog/summary"},
  {body:{type:"client-request",method:routeName,payload:{args:{}}}},{omitPayload:true},{payload:null},{payload:{args:{},extra:"note"}},
  {payload:{args:[]}},{payload:{args:{},note:0}},{payload:{args:{note:"read-only"}}},{raw:"no JSON"},
  {path:"/api/catalog"},{path:"/api/catalog/list/more"},{path:"/api/catalog/"},{path:"/outside"},
  {claim:"seen"},{claim:"source"},{claim:"none"},{interceptor:false},{dead:true},{missing:true},
  {continued:false},{responseGone:true},{limit:1},{declaredTooLarge:true},
  {path:"/api/"+special,methodName:special},{path:"/api/"+special,methodName:special,exact:true}];
let checkIndex=0;
function quoteJson(v){return "(json "+L(JSON.stringify(v))+")";}
async function run(options,role){
  const {path:pathname=ordinaryPath,method="POST",methodName=routeName,media="application/json",interceptor=true,
    claim="active",exactMethod=method,raw,limit=4096}=options;
  const payload=Object.hasOwn(options,"payload")?options.payload:{args:options.args??{limit:1}};
  const envelope=options.body??{type:"client-request",rpcId:"fixture",method:methodName,payload};
  if(options.omitPayload)delete envelope.payload;
  const content=raw??JSON.stringify(envelope);
  const data=Buffer.from(content), sizes=[Math.min(7,data.length),Math.max(0,data.length-7)];
  const p={principal:{kind:role},id:"same-label",signal:{aborted:!!options.dead}};
  const peerIndex=role==="owner"?8:5;
  const routes=Object.assign(new Routes(),{fetchRoutes:new Map(),interceptors:new Map()});
  let observed=null,lateRoute,lookedUp=false;
  function add(id){
    routes.fetchRoutes.set(pathname,{methods:new Set([exactMethod]),requestBody:options.initial??"buffered",
      fetch:()=>{observed=["exact",id];return new Response(null,{status:204});}});
  }
  if(options.exact)add(11);
  const policy=new Policy();
  policy.policies=new Map([["member",{policy:{bindings:principal=>{
    assert.equal(principal,p.principal);
    return options.grant===false?[]:[{role:{actions:[routeName]},resource:{kind:"global"},
      ...(options.conditional?{condition:({args})=>({kind:JSON.stringify(args.filter)===JSON.stringify({scope:"public"})?"allow":"deny",reason:"fixture"})}:{})}];
  }}}]]);
  const src=["limit","page","tags"].map(wire=>({wire,source:"json",codec:{mode:"src-json"}}));
  const filter={wire:"filter",source:"json",codec:{mode:"strict",create:()=>lookup(zod).z.object({scope:lookup(zod).z.unknown()})},acceptsUndefined:true};
  const g=Object.assign(new Gateway(),{ctx:{remoteAccess:policy,typert:{resources:{entries:()=>[]},local:{
    get:e=>claim==="active"&&e===routeName?{}:undefined,hasSeen:e=>claim==="seen"&&e===routeName}}},
    collectSrcClaims:()=>new Set(claim==="source"?[routeName]:[]),
    resolveDescriptor:(namespace,method)=>({namespace,method,invocation:{kind:"service"},parameters:[...src,filter]}),
    resourceReaders:()=>undefined,
    resolveReceiverContext:()=>{lookedUp=true;throw Error("finished observing receiver lookup");},
    prepareInvocation:async function(req,control){
      assert.equal(req.peer,p);
      observed=["ordinary",peerIndex,req.namespace+"/"+req.method,req.args];
      return prepare.call(this,req,control);
    }});
  const impl=g.dispatchRpc.bind(g);
  g.dispatchRpc=(ep,body,signal,peer)=>{
    assert.equal(peer,p);
    if(ep===special){observed=["reply",peerIndex,body];return {ok:true,value:null};}
    return impl(ep,body,signal,peer);
  };
  if(interceptor) wireGateway.call(g,{connection:{rpc:{intercept:(...a)=>routes.registerInterceptor({effect:f=>f()},...a)}}});
  const shared=routes.createSharedFetchHandler("/api");
  const selectedFetch=shared.fetch;
  shared.fetch=(req,selected)=>{
    lateRoute=routes.fetchRoutes.has(pathname)?(options.change==="replace"||options.change==="add"?22:11):undefined;
    return selectedFetch(req,selected);
  };
  async function* bodyChunks(){
    yield data.subarray(0,sizes[0]);
    if(options.change==="remove")routes.fetchRoutes.delete(pathname);
    if(options.change==="replace"||options.change==="add")add(22);
    yield data.subarray(sizes[0]);
  }
  const bridgeRoute=installRoute({waterfall:async (_key,_req,_res,next)=>{if(options.continued!==false)await next();}},shared,limit);
  const req=Object.assign(Readable.from(bodyChunks()),{
    method,url:pathname,socket:{destroyed:false},headers:{"content-type":media,...options.declaredTooLarge?{"content-length":String(limit+1)}:{}}});
  const res=Object.assign(new EventEmitter(),{destroyed:!!options.responseGone,writableEnded:false,
    writeHead:()=>{},write:()=>true,end(){this.writableEnded=true;}});
  const reg=new Registry();reg.owner={fiber:{uid:1},logger:{warn(){}}};
  // Liveness can change during the body read, after web admission.
  const laterDead=p.signal.aborted;
  p.signal.aborted=false;
  reg.providers=new Set([{provider:{authenticate:()=>options.missing?undefined:p}}]);
  const host=new Host();
  const hook=makeHook.call({isTrustedRequest:()=>options.trusted!==false,authentication:reg});
  host.ctx={bail:(_host,_name,request,rule)=>hook(request,rule)};
  host.responderFor=()=>({...bridgeRoute,handler:(req,res,got)=>{
    assert.equal(got,p);
    p.signal.aborted=laterDead;
    return bridgeRoute.handler(req,res,got);
  }});
  await http.call(host)(req,res);
  const exact=lateRoute!==undefined&&method===exactMethod?"some "+lateRoute:"none";
  const key=L(routeName);
  const table='{exact := fun _ _ => '+exact+', interceptor := '+interceptor+', active := fun e => '+(claim==="active")+' && e == '+key+
    ', seen := fun e => '+(claim==="seen")+' && e == '+key+', sourceClaim := fun e => '+(claim==="source")+' && e == '+key+
    ', role := fun _ => '+L(role)+', live := fun _ => '+!options.dead+'}';
  const carrier='{responseGone := '+!!options.responseGone+', continued := '+(options.continued!==false)+', buffered := '+
    !(options.exact&&exactMethod===method&&options.initial==="streaming")+', declaredTooLarge := '+!!options.declaredTooLarge+
    ', chunks := ['+sizes+'], limit := '+limit+'}';
  const parsed=raw===undefined?"some "+quoteJson(envelope):"none";
  const r="⟨"+[L(new URL(pathname,"http://fixture.invalid").pathname),L(method),L(media.split(";",1)[0].trim().toLowerCase()),parsed].join(",")+"⟩";
  const admitted="(webSample "+peerIndex+" "+(options.trusted!==false)+" "+!!options.missing+")";
  const name="trial"+checkIndex++;
  defs.push("private def "+name+"Table : Tables := "+table,"private def "+name+" := dispatch "+admitted+" "+carrier+" "+name+"Table "+r);
  check.observe("(target "+name+" == "+quoteJson(observed)+")",true);
  check.observe("lookupReached "+name+" "+name+"Table (accessView "+peerIndex+" "+(options.grant!==false)+" "+!!options.conditional+")",lookedUp);
}
// Observe own-property presence separately from a strict codec returning
// undefined. Only ordinary JSON is allowed on the HTTP side of this boundary.
function validatedCases(){
  defs.push('private def own (r : Option Entries) (keys : List String) : Json := match r with | none => Json.null | some xs => toJson (keys.map fun k => match valueAt xs k with | none => toJson ["absent"] | some none => toJson ["undefined"] | some (some v) => toJson [toJson "value",v])');
  const keys=["scope","token","context"];
  for(const ctxMode of [false,true])for(const semantics of ["identity","transform","undefined","reject","weak","lookup"])
  for(const optional of [false,true]){
    const mode=semantics==="weak"?"src-json":"strict";
    const source=semantics==="lookup"?"lookup":"json";
    const parse=v=>{
      switch(semantics){
        case "undefined":return undefined;
        case "transform":return {normalized:v};
        case "reject":throw Error("fixture codec failed");
        default:return v;
      }
    };
    const codec={mode,create:()=>({parse})};
    const param={wire:"scope",codec,source,acceptsUndefined:optional};
    const descriptor={parameters:[param],invocation:ctxMode?{kind:"context",wire:"context"}:{kind:"service"}};
    const leanCodec={undefined:"fun _ => some none",transform:'fun v => some (some (Json.mkObj [("normalized",v)]))',
      reject:"fun _ => none"}[semantics]??"fun v => some (some v)";
    const d='(⟨"catalog/list",'+(ctxMode?'some "context"':"none")+', [⟨"scope",'+L(source)+','+L(mode)+','+optional+','+leanCodec+'⟩]⟩ : Descriptor)';
    for(const raw of [{},{scope:null},{scope:{label:"fixture"}},{context:"s"},{context:"s",scope:0},{token:"fixture"}]){
      let observation;
      try{
        helpers.assertExactArguments(raw,descriptor,routeName);
        const out=helpers.validateArguments(descriptor,raw,routeName);
        observation=keys.map(k=>!Object.hasOwn(out,k)?["absent"]:out[k]===undefined?["undefined"]:["value",out[k]]);
      }catch(err){
        if(!String(err).includes("gateway/"))throw err;
        observation=null;
      }
      check.observe('(own (validate '+d+' '+quoteJson(raw)+') ["scope","token","context"] == '+quoteJson(observation)+')',true);
    }
  }
}
async function main(){
  for(const scenario of scenarios)for(const role of ["owner","member"])await run(scenario,role);
  validatedCases();
  console.log("Compared "+check.write()+" /api route decisions using the locked Zod decoder.");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
