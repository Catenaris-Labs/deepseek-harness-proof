// Compare admission, actual business entry and the first frame separately.
const assert = require("node:assert/strict");
const {oracle} = require("./oracle.cjs");

module.exports = async function compare(compiler, root, out, d, Service, runtime, callResources) {
  const {file,methods,declarations,load} = require("./source-fixture.cjs")(compiler,root);
  const tree = file("api/gateway/src/index.ts");
  const Gateway = methods(tree,["stream","openStream","prepareInvocation","resolveReceiverContext","resolveDescriptor",
    "resolveParameter","resourceReaders"], {...runtime.gatewayFns, ...runtime, callResources,
    ...load(declarations(tree,["NEVER_ABORTED_SIGNAL","EMPTY_ASYNC_ITERABLE","SRC_JSON_CODEC"]),
      "({NEVER_ABORTED_SIGNAL,EMPTY_ASYNC_ITERABLE,SRC_JSON_CODEC})")});
  const {Policy} = require("./gateway-fixture.cjs")(compiler,root);
  const observe = oracle(out,"WatchInvocationObservations","WatchInvocation",[
    "open WatchScope WatchInvocation GatewayApply GeneratedWatch Lean",
    'private def d := definition (fun _ => 1)',
    'private def reg (withdrawn : Bool) := let ds := [⟨action,descriptorId,d,true⟩]; ' +
      'let s := DescriptorRegistry.step {} (.register 0 ds); if withdrawn then DescriptorRegistry.step s (.withdraw 0 ds) else s',
    'private def tables (owner : Bool) : HttpRouting.Tables := ⟨fun _ _ => none,false,fun _ => false,' +
      'fun _ => false,fun _ => false,fun _ => if owner then "owner" else "member",fun _ => true⟩',
    'private def policy (dead : Bool) (grant : String) : HttpRouting.Access := access ⟨fun _ => !dead,fun _ => none,' +
      'fun _ _ => [],fun _ _ => true,fun _ _ _ _ => some [⟨"session",Remote.idKey (some grant),#[action],false,false,"allow"⟩]⟩ []',
    'private def db (missing : Bool) : Store := ⟨fun _ => some (if missing then none else some 1),fun _ => some "root",' +
      'fun _ => some none,fun _ => some none,none⟩',
    'private def host (missing mismatch : Bool) : Host := ⟨0,fun _ => none,fun _ => some (wireProvider (db missing) ' +
      '(fun _ => 7) (if mismatch then 2 else 1)),fun _ _ => some ⟨true,true,"workspaceFiles",true,"workspaceFiles"⟩,' +
      'fun _ _ => 3,fun _ _ _ _ => some 4,fun _ _ => some 5⟩',
    'private def fs (kind : String) (inside : Bool) : Backend := ⟨some,fun r path => some (r ++ "/" ++ path),' +
      'fun _ => some (some kind),fun _ _ => inside,fun _ => true⟩',
    'private def noStops : Stops := ⟨false,false,false,false,false⟩'
  ]);
  async function run({owner=false,grant="S",sid="S",path="entry",missing=false,withdrawn=false,mismatch=false,
    dead=false,kind="file",inside=true,args={workspaceFileScopeId:sid,path}} = {}) {
    const endpoint = d.namespace+"/"+d.method;
    const peer = {principal:{kind:owner?"owner":"member"},signal:dead?AbortSignal.abort():new AbortController().signal};
    const ctrl = new AbortController();
    let provider, admitted=false, entered=false, ready=false, closed=0, installs=0;
    const dbReads = [];
    const ctx = { on(){},effect(){},logger:{error:e=>{throw e}},inject:(_,cb)=>cb(ctx),
      get:key=>key==="sessions"?{get:id=>{dbReads.push(id);return missing?undefined:{id};}}:undefined,
      sandboxPolicy:{resolve:()=>({workspaceRoot:"root"})},typert:{lookups:{register:(_,p)=>{provider=p}}},
      fs:{resolve:async(input,opts)=>({targetKey:opts.cwd === undefined ? input : opts.cwd+"/"+input}),
        stat:async()=>({type:kind,version:"v"}),contains:()=>inside,
        watch:async(t)=>{assert.equal(t.targetKey,"root/"+path); installs++;return async()=>{closed++};}}
    };
    const service = new Service(ctx,{});
    const pol = new Policy();
    pol.policies = new Map([["member",{policy:{bindings:()=>[{resource:{kind:"session",id:grant},role:{actions:[endpoint]}}]}}]]);
    pol.report=()=>{};
    const gateway = new Gateway();
    gateway.ctx = {
      remoteAccess:pol, get: k=>{assert.equal(k,d.service);return service;},
      typert:{local:{get:ep=>ep===endpoint&&!withdrawn?d:undefined,hasSeen:()=>true},
        lookups:{get:key=>key!==provider.parameter?undefined:mismatch?{...provider,wireTypeSymbol:"other"}:provider},
        resources:{entries:()=>[]}},
      extend:({invocation})=>({get:()=>({changes:(scope,p,signal)=>{
        entered=true;
        assert.equal(scope.sessionId,sid); assert.equal(p,path); assert.equal(invocation.signal,signal);
        return service.changes(scope,p,signal);
      }})})
    };
    const resolve = gateway.resolveReceiverContext.bind(gateway);
    gateway.resolveReceiverContext = (...xs)=>{admitted=true;return resolve(...xs)};
    try {
      const stream = await gateway.stream({namespace:d.namespace,method:d.method,args,signal:ctrl.signal,peer});
      const iterator = stream[Symbol.asyncIterator]();
      try {
        const first = await iterator.next(); assert.deepEqual(first.value,{kind:"ready"}); ready=true;
      } finally { await iterator.return(); }
    } catch (error) {
      if (!(error instanceof runtime.RemoteError)) throw error;
    }
    assert.equal(closed,installs);
    if (!admitted) assert.deepEqual(dbReads,[]);
    const argTerm = '⟨1,action,(Json.parse '+JSON.stringify(JSON.stringify(args))+').toOption.getD .null⟩';
    const common = '(reg '+withdrawn+') (fun _ => none) (tables '+owner+') (policy '+dead+' '+JSON.stringify(grant)+') '+argTerm;
    const enter = '(invocation '+common+' (host '+missing+' '+mismatch+') true).isSome';
    observe.observe('(admit '+common+').isSome',admitted);
    observe.observe(enter,entered);
    observe.observe('('+enter+' && (start (db '+missing+') (fs '+JSON.stringify(kind)+' '+inside+') noStops '+
      JSON.stringify(sid)+' '+JSON.stringify(path)+').isSome)',ready);
  }
  for (const owner of [false,true]) for (const grant of ["S","other"]) {
    for (const changes of [{},{missing:true},{dead:true},{withdrawn:true},{mismatch:true},{path:""},
      {kind:"directory",inside:true},{kind:"directory",inside:false},{sid:"other"},
      {args:{workspaceFileScopeId:"S"}},{args:{workspaceFileScopeId:1,path:"entry"}},
      {args:{workspaceFileScopeId:"S",path:["entry"]}},{args:{workspaceFileScopeId:"S",path:"entry",extra:true}}])
      await run({owner,grant,...changes});
  }
  console.log("Generated workspace descriptor gateway and subscription observations:",observe.write());
};
