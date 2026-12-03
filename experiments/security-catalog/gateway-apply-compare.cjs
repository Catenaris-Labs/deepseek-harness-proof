// Compare the actual Reflect.apply boundary, including this, the method member,
// request peer, raw invocation metadata, ordered arguments and signal identity.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs"),{Policy,FixtureError}=require("./gateway-fixture.cjs")(compiler,dsh);
const tree=file("api/gateway/src/index.ts"), rawAccess=file("api/gateway/src/access.ts");
const names=["methodSignal","assertPeerLive","isPlainObject","isObject","assertJsonValue","assertExactArguments",
  "decode","validateArguments","endpointOf","originalOf","readBinding","validateBinding","isIterable","releaseUplink"];
const never=new AbortController().signal;
const code=declarations(tree,names)+"\n"+tree.statements.find(n=>n.name?.text==="GatewayInvocation").getText();
const fns=load(code,"({"+names.join(",")+",GatewayInvocation})",{symbols:{original:Symbol()},TypertGatewayError:FixtureError,NEVER_ABORTED_SIGNAL:never});
const Gateway=methods(tree,["resolveDescriptor","invoke","prepareInvocation","resolveParameter","resolveReceiverContext",
  "invokePrepared","stream","openStream"],{...fns,TypertGatewayError:FixtureError,RemoteError:FixtureError,
    remoteErrorOf:()=>undefined,remoteCancelled:()=>Error("cancelled"),cancellableStream:s=>s,NEVER_ABORTED_SIGNAL:never,
    EMPTY_ASYNC_ITERABLE:{},SRC_JSON_CODEC:{mode:"src-json"},
    callResources:load(declarations(rawAccess,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources")});
const defs=['open GatewayApply Lean','private def parseRaw (s : String) := (Json.parse s).toOption.getD .null',
  'private def param (n src mode : String) : HttpRouting.Param := ⟨n,src,mode,false,fun j => if n = "label" then some (some (toJson "checked")) else some (some j)⟩',
  'private def lkp (key wire : String) : Lookup := ⟨key,wire,"strict",1,fun v => some v⟩',
  'private def defn (ctx renamed stream cancel : Bool) : Definition := ⟨[param "label" "json" "strict", param "ref" "lookup" "strict",param "ref2" "lookup" "strict", param "extra" "json" "src-json"],"fixture","catalog","list",if renamed then some "execute" else none,stream,cancel,if ctx then some (lkp "context" "tenant") else none,fun p => some (lkp (if p.wire = "ref2" then "second" else "resource") p.wire)⟩',
  'private def reg (d : Definition) (withdrawn : Bool) : DescriptorRegistry.State Definition := let s := DescriptorRegistry.step {} (.register 0 [⟨"catalog/list","id",d,true⟩]); if withdrawn then DescriptorRegistry.step s (.withdraw 0 [⟨"catalog/list","id",d,true⟩]) else s',
  'private def tables (owner : Bool) : HttpRouting.Tables := ⟨fun _ _ => none,false,fun _ => false,fun _ => false,fun _ => false,fun _ => if owner then "owner" else "member",fun _ => true⟩',
  'private def checks (live grant : Bool) : HttpRouting.Access := ⟨fun _ => live,fun _ => none,fun _ _ => [],fun _ _ => true,fun _ _ _ _ => some (if grant then [⟨"global","",#["catalog/list"],false,false,"allow"⟩] else [])⟩',
  'private def provider (key : String) (isCtx : Bool) (fault : String) : Option Provider := let target := if isCtx then "context" else "lookup"; let wire := if isCtx then "tenant" else "ref"; if fault = target ++ "-missing" then none else some ⟨if fault = target ++ "-wire" then "wrong" else wire,if fault = target ++ "-type" then 2 else 1,fun raw => if raw != some (toJson key) || fault = target ++ "-empty" then none else some (if isCtx then 2 else 19)⟩',
  'private def host (fault : String) : Host := ⟨1,fun _ => provider "T" true fault,fun k => if k = "second" then some ⟨"ref2",1,fun v => if v == some (toJson "S") then some 20 else none⟩ else provider "R" false fault,fun _ svc => if fault = "base" then none else some ⟨fault != "binding",fault != "original",if fault = "service" then "wrong" else svc,true,if fault = "namespace" then "wrong" else "catalog"⟩,fun _ stream => if stream then 31 else 30,fun ctx _ _ _ => some (100+ctx),fun _ member => if fault = "method" then none else some (if member = "execute" then 9 else 8)⟩',
  'private def argText : Arg → String | .missing => "undefined" | .resolved n => "resolved" ++ toString n | .signal n => "signal" ++ toString n | .json j => j.getStr?.toOption.getD "null"',
  'private def obs (p : Prepared) : Array String := #[toString p.request.peer,p.request.endpoint,p.service,p.member,toString p.receiver,toString p.methodRef] ++ (p.args.map argText).toArray'
];
const check=oracle(out,"GatewayApplyObservations","GatewayApply",defs);
const plain={mode:"src-json"};
async function scenario({ctx=true,alias=true,stream=false,via=stream,cancel=true,owner=false,grant=true,live=true,
  withdrawn=false,extra=false,fault="",throws=false,rotate=false}={}) {
  const g=new Gateway(), p={principal:{kind:owner?"owner":"member"},signal:new AbortController().signal};
  if(!live)p.signal=AbortSignal.abort();
  const signal=new AbortController().signal, resolved={token:19}, second={token:20}, completions=[], seen=[];
  const strict=fn=>({mode:"strict",typeSymbol:"ID",create:()=>({parse:fn})});
  const param=(n,source,codec)=>({name:n,wire:n,source,codec,...source==="lookup"?{lookup:"resource"}:{}});
  const d={namespace:"catalog",method:"list",service:"fixture",implementation:alias?"execute":undefined,mode:stream?"stream":undefined,
    invocation:ctx?{kind:"context",context:"context",wire:"tenant",codec:strict(v=>v)}:{kind:"direct"},
    parameters:[param("label","json",strict(()=>"checked")),param("ref","lookup",strict(v=>v)),{...param("ref2","lookup",strict(v=>v)),lookup:"second"},param("extra","json",plain)],
    cancellation:cancel?{parameter:"signal"}:undefined};
  let active=d;
  const args={label:"raw",ref:"R",ref2:"S",...(ctx?{tenant:"T"}:{}),...(extra?{extra:"tail"}:{})};
  if(fault==="args")args.other=true;
  const base={}, host={};
  function serviceContext(i) {
    return {get:()=>fault==="base"?undefined:base,extend({invocation}){
      const v={};
      for (const k of ["execute","list"]) if(fault!=="method")v[k]=function(...xs){
        assert.equal(this,v);assert.equal(invocation.peer,p);assert.equal(invocation.request.args,args);
        assert.equal(invocation.service,"fixture");assert.equal(invocation.request.namespace+"/"+invocation.request.method,"catalog/list");
        if(!stream)assert.equal(invocation.signal,signal);
        if(cancel)assert.equal(xs.at(-1),invocation.signal);
        assert.deepEqual(completions,["second","resource"]);
        seen.push([String(owner?8:5),"catalog/list",invocation.service,k,String(i+100),k==="execute"?"9":"8",
          ...xs.map(a=>a===resolved?"resolved19":a===second?"resolved20":a===undefined?"undefined":a===invocation.signal?(stream?"signal31":"signal30"):a)]);
        if(throws)throw Error("fixture business exit");
        return stream?[]:true;
      };
      return {get:key=>{assert.equal(key,"fixture");return v;}};
    }};
  }
  base.typertRemote=fault==="binding"?null:{service:fault==="original"?{}:base,serviceKey:fault==="service"?"other":"fixture",namespace:fault==="namespace"?"other":"catalog"};
  const getProvider=target=>fault===target+"-missing"?undefined:{wire:fault===target+"-wire"?"wrong":target==="lookup"?"ref":"tenant",
    wireTypeSymbol:fault===target+"-type"?"wrong":"ID",resolve:async raw=>{
      assert.equal(raw,target==="lookup"?"R":"T");
      return fault===target+"-empty"?undefined:target==="lookup"?resolved:serviceContext(2);
    }};
  const pol=new Policy();pol.policies=new Map([["member",{policy:{bindings:principal=>{
    assert.equal(principal,p.principal);return grant?[{resource:{kind:"global"},role:{actions:["catalog/list"]}}]:[];
  }}}]]);pol.report=()=>{};
  Object.assign(host,serviceContext(1),{typert:{local:{get:()=>withdrawn?undefined:active,hasSeen:()=>true},contexts:{getHost:()=>getProvider("context")},
    lookups:{get:key=>{
      if(key==="second")return {wire:"ref2",wireTypeSymbol:"ID",resolve:async id=>{assert.equal(id,"S");completions.push("second");return second;}};
      const first=getProvider("lookup");
      return first && {...first,resolve:async id=>{await new Promise(resolve=>setImmediate(resolve));completions.push("resource");if(rotate)active={...d,implementation:alias?undefined:"execute"};return first.resolve(id);}};
    }},resources:{entries:()=>[]}},remoteAccess:pol});
  g.ctx=host;g.resourceReaders=()=>undefined;
  const req={namespace:"catalog",method:"list",args,peer:p,signal};
  const labels=rotate?[alias,!alias]:[alias];
  for(const selectedAlias of labels) {
    completions.length=0;
    seen.length=0;
    try {await g[via?"stream":"invoke"](req);}catch(error){
      if(!(error instanceof FixtureError)&&error.message!=="fixture business exit")throw error;
    }
    const flags=[ctx,selectedAlias,stream,cancel].join(" "),peer=owner?8:5;
    const expr="invocation (reg (defn "+flags+") "+withdrawn+") (fun _ => none) (tables "+owner+") (checks "+
      live+" "+grant+") ⟨"+peer+',"catalog/list",parseRaw '+L(JSON.stringify(args))+"⟩ (host "+L(fault)+") "+via;
    check.observe("(("+expr+").toList.map obs).toArray",seen);
  }
}
(async()=>{
  for(const ctx of [false,true])for(const alias of [false,true])for(const stream of [false,true])for(const cancel of [false,true])
    for(const extra of [false,true]) await scenario({ctx,alias,stream,cancel,extra});
  for(const stream of [false,true]) {
    await scenario({stream,rotate:true});
    for(const fault of ["context-missing","context-wire","context-type","context-empty","lookup-missing","lookup-wire","lookup-type","lookup-empty",
      "binding","original","service","namespace","args","base","method"])await scenario({stream,fault});
    for(const x of [{owner:true,grant:false},{grant:false},{live:false},{withdrawn:true},{via:!stream},{throws:true}])await scenario({stream,...x});
  }
  console.log("Recorded "+check.write()+" gateway business method entry observations.");
})().catch(error=>{console.error(error);process.exitCode=1;});
