// Replay named JSON arguments through the pinned unary gateway, lookup, service,
// result codec and multipart response. The two nominal sessions have distinct bytes.
const assert = require("node:assert/strict");
const {posix} = require("node:path");
const {oracle} = require("./oracle.cjs");

module.exports = async function compare(compiler, root, out, descriptor, fullResponse) {
  const fixture = require("./source-fixture.cjs")(compiler,root);
  const runtime = require("./gateway-runtime-fixture.cjs")(compiler,root);
  const Service = require("./workspace-watch-service.cjs")(compiler,root,runtime,true);
  const {Policy} = require("./gateway-fixture.cjs")(compiler,root);
  const source = fixture.file("api/gateway/src/index.ts");
  const resources = fixture.file("api/gateway/src/access.ts");
  const callResources = fixture.load(fixture.declarations(resources,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources");
  const constants = ["NEVER_ABORTED_SIGNAL","EMPTY_ASYNC_ITERABLE","SRC_JSON_CODEC"];
  const Gateway = fixture.methods(source,["invokeRpc","invokePrepared","prepareInvocation","resolveReceiverContext",
    "resolveDescriptor","resolveParameter","resourceReaders"],{...runtime.gatewayFns,...runtime,callResources,
    ...fixture.load(fixture.declarations(source,constants),"({"+constants.join(",")+"})")});
  const endpoint = descriptor.namespace+"/"+descriptor.method;
  const codec = descriptor.parameters.find(p=>p.name==="options").codec.create();
  const quote = JSON.stringify;
  const json = data => '(Json.parse '+quote(quote(data))+').toOption.getD .null';
  const dbAndHost = [
    'open Lean GatewayApply ByteAccess GeneratedByteAccess',
    'private def d := definition (fun _ => 1)',
    'private def tables (owner : Bool) : HttpRouting.Tables := ⟨fun _ _ => none,false,fun _ => false,fun _ => false,fun _ => false,fun _ => if owner then "owner" else "member",fun _ => true⟩',
    'private def policy (dead : Bool) (grant : String) : HttpRouting.Access := ⟨fun _ => !dead,fun _ => none,fun _ _ => [],fun _ _ => true,fun _ _ _ _ => some [⟨"session",Remote.idKey (some grant),#[action],false,false,"allow"⟩]⟩',
    'private def store : WatchScope.Store := ⟨fun id => some (if id == "S" then some 1 else if id == "T" then some 2 else none),fun id => some (if id == 1 then "/S" else "/T"),fun _ => some none,fun _ => some none,none⟩',
    'private def host (mismatch : Bool) : Host := ⟨0,fun _ => none,fun _ => some (WatchScope.wireProvider store (fun q => if q.sid == "S" then 7 else 8) (if mismatch then 2 else 1)),fun _ _ => some ⟨true,true,"workspaceFiles",true,"workspaceFiles"⟩,fun _ _ => 3,fun _ _ _ _ => some 4,fun _ _ => some 5⟩',
    'private def registry (off : Bool) := let ds := [⟨action,descriptorId,d,true⟩]; let s := DescriptorRegistry.step {} (.register 0 ds); if off then DescriptorRegistry.step s (.withdraw 0 ds) else s',
    'private def fs : BytePreview.Fs := ⟨fun _ => true,fun _ _ => some "file",fun root p => some (if p.startsWith "/" then p else root ++ "/" ++ p),fun _ => some ⟨"file","v",some 4⟩,fun _ => some 4,fun key start last => some [BytePreview.fromFile (if key.startsWith "/S/" then [11,12,13,14] else [21,22,23,24]) start (last+1-start)]⟩',
    'private def engine (owner dead off mismatch : Bool) (grant : String) : Engine := ⟨registry off,fun _ => none,tables owner,policy dead grant,[],host mismatch,fun id => if id == 7 then some ⟨"S","/S"⟩ else if id == 8 then some ⟨"T","/T"⟩ else none,fun _ => fs,⟨fun p => if p == "entry" then some p else none,fun key p => some (if key.startsWith "/S/" then "/S/sub/" ++ p else "/T/sub/" ++ p)⟩,3,6⟩'
  ];
  const check = oracle(out,"ByteAccessObservations","ByteAccess",dbAndHost);
  for (const input of [null,0,false,[],{}, {extra:123},{baseFile:"sub/base",x:1},{baseFile:null},
    {range:[]},{range:null},{range:{}},{range:{offset:0,length:2,extra:true}},{range:{length:1.25}},
    {range:{offset:"0"}},{range:{length:null}},{range:{offset:Number.MAX_SAFE_INTEGER+1}}]) {
    const decoded = codec.safeParse(input);
    const expected = decoded.success ? 'some ('+json(decoded.data)+')' : 'none';
    check.observe('(options ('+json(input)+') == '+expected+')',true);
  }
  async function run({sid="S",owner=false,dead=false,off=false,mismatch=false,grant=sid,opts={},path="entry",
    args={workspaceFileScopeId:sid,path,options:opts}} = {}) {
    const reads = [];
    let provider,entered=false,admitted=false;
    const peer = {principal:{kind:owner?"owner":"member"},signal:dead?AbortSignal.abort():new AbortController().signal};
    const ctx = {on(){},effect(){},inject:(_,cb)=>cb(ctx),logger:{error:e=>{throw e}},
      get:k=>k==="sessions"?{get:id=>{reads.push(id);return ["S","T"].includes(id)?{id}:undefined;}}:undefined,
      sandboxPolicy:{resolve:({session})=>({workspaceRoot:"/"+session.id})},
      typert:{lookups:{register:(_,p)=>{provider=p;}}}};
    const bytes = key => Uint8Array.from(key.startsWith("/S/")?[11,12,13,14]:[21,22,23,24]);
    ctx.fs = {resolve:async(p,{cwd})=>({targetKey:posix.resolve(cwd??"/",p)}),processPath:t=>t.targetKey,
      lstat:async()=>({type:"file"}),stat:async()=>({type:"file",version:"v",size:4}),
      readBytes:async t=>bytes(t.targetKey),readByteRange:async(t,w)=>bytes(t.targetKey).slice(w.offset,w.offset+w.length)};
    const service = new Service(ctx,{maxBytes:3,maxFileBytes:6});
    const pol = new Policy();
    pol.policies = new Map([["member",{policy:{bindings:()=>[{resource:{kind:"session",id:grant},role:{actions:[endpoint]}}]}}]]);
    pol.report=()=>{};
    const gateway=new Gateway();
    gateway.ctx={remoteAccess:pol,get:key=>{assert.equal(key,descriptor.service);return service;},
      typert:{local:{get:k=>!off && k===endpoint?descriptor:undefined,hasSeen:()=>true},
        lookups:{get:k=>k!==provider.parameter?undefined:mismatch?{...provider,wireTypeSymbol:"other"}:provider},
        resources:{entries:()=>[]}},extend:({invocation})=>({get:()=>({readBytes:(scope,path,options,signal)=>{
          entered=true;
          assert.equal(signal,invocation.signal);
          assert.equal(scope.sessionId,args.workspaceFileScopeId);
          assert.deepEqual(options,codec.parse(args.options));
          return service.readBytes(scope,path,options,signal);
        }})})};
    const resolve=gateway.resolveReceiverContext.bind(gateway);
    gateway.resolveReceiverContext=(...xs)=>{admitted=true;return resolve(...xs);};
    const result=await gateway.invokeRpc(endpoint,{args},new AbortController().signal,peer);
    if(!admitted)assert.deepEqual(reads,[]);
    let expected="none";
    if(result.ok){
      const parts=await fullResponse("fixture",result).formData();
      const meta=JSON.parse(parts.get("metadata"));
      const v=meta.result.value,[att]=meta.attachments;
      const payload=[...new Uint8Array(await parts.get(att.part).arrayBuffer())];
      expected='some ⟨'+[quote(v.absolutePath),quote(v.version),'some '+v.bytes,v.offset,v.eof,
        '['+att.path.map(quote).join(',')+']',quote(att.part),'['+payload.join(',')+']'].join(',')+'⟩';
    }
    const e='(engine '+[owner,dead,off,mismatch,quote(grant)].join(' ')+')';
    const req='(⟨1,action,'+json(args)+'⟩ : Request)';
    const common=e+'.registry '+e+'.source '+e+'.tables (access '+e+'.policy []) '+req;
    check.observe('(admit '+common+').isSome',admitted);
    check.observe('(invocation '+common+' '+e+'.host false).isSome',entered);
    check.observe('(reply '+e+' '+req+' == '+expected+')',true);
    return result.ok;
  }
  assert.equal(await run(),true);
  for(const sid of ["S","T"]) {
    for(const opts of [{range:{offset:1,length:2}},{range:{}},{baseFile:"sub/base",range:{offset:3}},
      {range:{offset:6}},{range:{length:0}},{range:{length:4}},{range:{length:1.5}},
      {extra:true,range:{length:2,unused:0}},{range:null},null]) await run({sid,opts});
    for(const other of [{grant:"other"},{owner:true,grant:"other"},{dead:true},{off:true},{mismatch:true},
      {args:{workspaceFileScopeId:sid,path:"entry"}},{args:{workspaceFileScopeId:sid,path:12,options:{}}},
      {args:{workspaceFileScopeId:sid,path:"entry",options:{},extra:true}}])await run({sid,...other});
  }
  await run({sid:"missing"});
  console.log("Unary byte gateway, options and multipart observations:",check.write());
};
