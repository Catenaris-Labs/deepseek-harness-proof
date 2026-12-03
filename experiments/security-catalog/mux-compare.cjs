// Execute the pinned handlers on in-memory connections. The source owns the
// maps, parsing, Peer closures and pump promises. No service method is called.
const assert = require("node:assert/strict");
const {EventEmitter} = require("node:events");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,only,decl} = require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle} = require("./oracle.cjs");
const gateway=file("api/gateway/src/index.ts"), ws=file("api/gateway/src/stream-server.ts");
const proto=file("api/gateway/src/stream-protocol.ts"), token=file("host/authentication-token/src/index.ts");
const web=file("host/webserver/src/index.ts");
const muxPath=decl(proto,"REMOTE_STREAM_MUX_PATH").initializer.text;
const eventsEndpoint=decl(proto,"REMOTE_EVENT_STREAM_ENDPOINT").initializer.text;
const hook=(tree,receiver,event)=>only(tree,n=>ts.isCallExpression(n)&&n.expression.getText()===receiver&&n.arguments[0]?.text===event).arguments[1];
const operator=load("function make(apiPeers,sockets,active,auth,webCtx){return "+hook(token,"webCtx.on","webserver/upgrade").getText()+"}","make");
const hostEntry=load("function make(){return "+hook(web,"this.server.on","upgrade").getText()+"}","make");
const routeDecl=only(gateway,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="route"&&n.initializer?.getText().includes("mux.handleUpgrade"));
const makeRoute=load("function make(mux){return "+routeDecl.initializer.getText()+"}","make",{REMOTE_STREAM_MUX_PATH:muxPath});
const listenMux=decl(decl(gateway,"listen"),"mux").initializer.arguments[0];
const makeOpener=load("function make(){return "+listenMux.getText()+"}","make");
const wireHelpers=load(declarations(gateway,["assertPeerLive","requireInteractions","remoteRequest","isObject","isPlainObject"]),
  "({assertPeerLive,requireInteractions,remoteRequest})",{TypertGatewayError:Error});
const Wire=methods(gateway,["openWireStream"],{...wireHelpers,REMOTE_EVENT_STREAM_ENDPOINT:eventsEndpoint,releaseUplink(){}});
const bindPeer=load(declarations(ws,["bindPeer"]),"bindPeer");
const rawText=load(declarations(ws,["rawText"]),"rawText");
const jsonSource=file("typert/protocol/src/json-value.ts");
const isRemoteJsonValue=load(declarations(jsonSource,["isRemoteJsonValue","visitJsonValue"]),"isRemoteJsonValue");
const parser=load(declarations(proto,["validId","isRecord","exactKeys","parseMessage","parseRemoteStreamClientMessage"]),"parseRemoteStreamClientMessage",{isRemoteJsonValue});
const calls=[];
class Inbox {
  push(value){calls.push([this,"item",value]);}
  end(){calls.push([this,"end"]);}
  fail(err){if(err.message==="Remote stream cancelled")calls.push([this,"cancel"]);}
}
const cls=only(ws,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteStreamMuxConnection");
const Connection=load(cls.getText(),"RemoteStreamMuxConnection",{parseRemoteStreamClientMessage:parser,rawText,
  UplinkInbox:Inbox,WebSocket:{OPEN:1},remoteErrorOf:()=>undefined});
const Host=methods(web,["authPolicy","authorize"]);
const definitions=["open MuxAdmission Lean",
  'private def json (s : String) := (Json.parse s).toOption.getD Json.null',
  'private def peerCode (p : Option Nat) := p.getD 0',
  'private def seen (p : Nat) (live : Bool) (ep : String) (data : Json) := match request (fun _ => live) p ep data with | none => Json.null | some (q,k,a) => Json.arr #[toJson q,toJson k,a]',
  'private def table (role : String) : HttpRouting.Tables := ⟨fun _ _ => none,false,fun _ => false,fun _ => false,fun _ => false,fun _ => role,fun _ => true⟩',
  'private def access (p : Peer) (grant : Bool) : HttpRouting.Access := {liveAtPrepare := fun _ => true, descriptor := fun ep => some ⟨ep,none,[⟨"tag","json","src-json",false,fun v => some (some v)⟩]⟩,resources := fun _ _ => [],available := fun _ _ => true,bindings := fun actual _ _ _ => if actual == p && grant then some [⟨"global","",#["catalog/list"],false,false,"allow"⟩] else some []}',
  'private def itemView (xs : List (String × Option Json)) := Json.arr (xs.map (fun (id,v) => Json.arr #[toJson id,toJson v.isSome,v.getD Json.null])).toArray',
  'private def idsAt (history : List (Nat × Frame)) (k : Nat) := (history.foldl update fun _ => []) k'];
const check=oracle(out,"MuxObservations","MuxAdmission",definitions);
const tick=()=>new Promise(r=>setImmediate(r));
function socket(){
  return Object.assign(new EventEmitter(),{destroyed:false,closed:false,readyState:0,
    end(){this.destroy();},destroy(){if(!this.closed){this.destroyed=true;this.closed=true;this.emit("close");}},
    close(){this.destroy();}});
}
function peer(index){
  return {index,id:"shared-label",interactions:"answer",signal:{aborted:false},
    ctx:{effect:f=>f()},dispose:async()=>{}};
}
const bools=[false,true];

async function middlewareCases(){
  for(const same of bools)for(const cookie of bools)for(const active of bools)
    for(const aborted of bools)for(const occupied of bools)for(const closed of bools){
      const p=peer(1), sock=socket();
      p.signal.aborted=aborted;
      const registry=new Map([[p.id,same?p:peer(2)]]);
      const sockets=new Map(occupied?[[p,true]]:[]);
      const webCtx={webServer:{protocol:"http:"},effect:f=>{if(closed)sock.destroy(); f(); return ()=>{};}};
      const run=operator(registry,sockets,active,{authenticateApi:()=>cookie?p.id:undefined},webCtx);
      let continued=false;
      await run({url:muxPath},sock,Buffer.alloc(0),p,async()=>{continued=true;});
      const args=[same,cookie,active,aborted,occupied,closed].join(" ");
      check.observe("muxContinues "+args,continued);
      sock.destroy();
    }
}
function install(g,scopeOK=true,accepted=true){
  const connections=[], errors=[];
  class Observed extends Connection {
    constructor(...args){super(...args);connections.push(this);}
  }
  const Server=methods(ws,["handleUpgrade"],{RemoteStreamMuxConnection:Observed,bindPeer});
  const mux=Object.assign(new Server(),{connections:new Set(),missedHeartbeats:new Map(),startHeartbeat(){},
    open:makeOpener.call(g),streamInboxBytes:4096,streamOutboxBytes:4096,
    server:{handleUpgrade(_r,s,_h,callback){if(accepted)callback(s);}}});
  const route=makeRoute(mux);
  function connect(p,admit=true,live=true){
    const sock=socket();
    if(!scopeOK)p.ctx.effect=()=>{throw Error("inactive fixture scope");};
    const registry=new Map(), activeSockets=new Map();
    const middleware=operator(registry,activeSockets,true,{authenticateApi:()=>undefined},{webServer:{protocol:"http:"}});
    const host=Object.assign(new Host(),{upgrades:new Map([[muxPath,route]]),upgradedSockets:new Set(),
      ctx:{logger:{warn:e=>errors.push(e)},bail:()=>admit?{kind:"allow",peer:p}:{kind:"deny",status:401},
        waterfall:(_owner,_event,req,s,head,selected,next)=>middleware(req,s,head,selected,async()=>{
          if(!live)s.destroy();await next();
        })}});
    hostEntry.call(host)({url:muxPath,headers:{},method:"GET"},sock,Buffer.alloc(0));
    return sock;
  }
  return {connections,connect,errors,mux};
}
async function admissionCases(){
  for(const admit of bools)for(const live of bools)for(const handshake of bools)for(const scoped of bools){
    const env=install(new Wire(),scoped,handshake), p=peer(1);
    const sock=env.connect(p,admit,live);
    await tick();
    assert.deepEqual(env.errors,[]);
    check.observe("peerCode (connected "+(admit?"(some (some 1))":"none")+" ⟨false,false,true,false,false,false,"+
      [live,handshake,scoped].join(",")+"⟩)",env.connections.length?p.index:0);
    sock.destroy();
    await Promise.all(env.mux.connections);
  }
}
async function ordinaryCases(){
  const g=new Wire(), observations=[];
  g.openStream=async req=>{observations.push([req.peer,req.namespace+"/"+req.method,req.args]);return [];};
  g.openRemoteEvents=async()=>[];
  const env=install(g);
  const peers=[peer(1),peer(2)], sockets=peers.map(p=>env.connect(p));
  await tick();
  assert.equal(env.connections.length,2);
  for(const p of peers)for(const live of bools)for(const [ep,data] of [
    ["catalog/list",{args:{}}],["catalog/read",{args:{field:"summary"}}],
    ["catalog",{args:{}}],["catalog/list",{args:[]}],[eventsEndpoint,{args:{}}]
  ]){
    observations.length=0;
    p.signal.aborted=!live;
    try{await env.connections[p.index-1].open(ep,data,new Inbox(),new AbortController(),{});}
    catch(e){assert.ok(!live||ep==="catalog"||Array.isArray(data.args));}
    const v=observations[0];
    if(v)assert.equal(v[0],p);
    const term="seen "+p.index+" "+live+" "+L(ep)+" (json "+L(JSON.stringify(data))+")";
    const result=v?[v[0].index,v[1],v[2]]:null;
    check.observe("("+term+") == json "+L(JSON.stringify(result)),true);
  }
  sockets.forEach(s=>s.destroy());
  await Promise.all(env.mux.connections);
}
async function resourceCases(){
  const {Policy}=require("./gateway-fixture.cjs")(compiler,dsh);
  const helpers=load(declarations(gateway,["assertPeerLive","isPlainObject","isObject","assertJsonValue","assertExactArguments",
    "decode","validateArguments","endpointOf"]), "({assertPeerLive,isPlainObject,isObject,assertExactArguments,validateArguments,endpointOf})",
    {TypertGatewayError:Error});
  const access=file("api/gateway/src/access.ts");
  const Native=methods(gateway,["prepareInvocation","openStream","openWireStream"],{...helpers,...wireHelpers,RemoteError:Error,
    TypertGatewayError:Error,REMOTE_EVENT_STREAM_ENDPOINT:eventsEndpoint,
    callResources:load(declarations(access,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources")});
  for(const role of ["owner","member"])for(const grant of bools){
    const p=peer(2);
    p.principal={kind:role,id:p.id};
    const policy=new Policy();
    policy.policies=new Map([["member",{policy:{bindings:principal=>{
      assert.equal(principal,p.principal);
      return grant?[{role:{actions:["catalog/list"]},resource:{kind:"global"}}]:[];
    }}}]]);
    let reached=false;
    const observed=Error("receiver lookup observed");
    const g=Object.assign(new Native(),{ctx:{remoteAccess:policy,typert:{resources:{entries:()=>[]}}},
      resolveDescriptor:(namespace,method)=>({namespace,method,invocation:{kind:"service"},
        parameters:[{wire:"tag",source:"json",codec:{mode:"src-json"}}]}),
      resourceReaders:()=>undefined,resolveReceiverContext:()=>{reached=true;throw observed;}});
    const env=install(g), sock=env.connect(p);
    await tick();
    for(const data of [{args:{}},{args:{tag:"summary"}},{args:{other:0}}]){
      reached=false;
      const ep="catalog/list";
      await assert.rejects(env.connections[0].open(ep,data,new Inbox(),new AbortController(),{}),e=>
        e===observed||e.message==="remote-access/denied"||e.message==="gateway/arguments-invalid");
      check.observe("receiver (some 2) (table "+L(role)+") (access 2 "+grant+") "+L(ep)+" (json "+L(JSON.stringify(data))+")",reached);
    }
    sock.destroy();await Promise.all(env.mux.connections);
  }
}
async function trace(){
  const g=new Wire(), opened=[];
  g.openStream=req=>{
    const pending=Promise.withResolvers();
    opened.push({peer:req.peer,inbox:req.uplink,pending});
    return pending.promise;
  };
  const env=install(g);
  const peers=[peer(1),peer(2)], sockets=peers.map(p=>env.connect(p));
  await tick();
  const history=[], inputs=[], actions={open:"openStream",item:"item",end:"finish",cancel:"cancel",settled:"settled"};
  const seq=[[0,"open","s"],[1,"open","s"],[0,"item","s"],[1,"item","s"],[0,"item","s"],[1,"item","s"],[1,"end","s"],[0,"cancel","s"],
    [0,"item","absent"],[0,"settled","s"],[0,"open","s"],[1,"settled","s"],[1,"item","s"],[0,"open","t"],
    [1,"open","t"],[0,"end","t"],[0,"settled","s"],[1,"cancel","t"],[1,"settled","t"],[0,"settled","t"]];
  for(const [k,type,id] of seq){
    const c=env.connections[k], f="⟨"+L(id)+",."+actions[type]+"⟩";
    const prev="["+history.join(",")+"]";
    const before=c.streams.get(id);
    const val=type!=="item"?undefined:[undefined,null,{summary:"first"},{summary:"second"}][history.length%4];
    if(type==="settled"){
      assert.ok(before);
      opened.find(row=>row.inbox===before.inbox).pending.resolve([]);
      await before.done;
    }else{
      const starts=opened.length, deliveries=calls.length;
      const msg={type,streamId:id,...val!==undefined?{value:val}:{},...type==="open"?{endpoint:"catalog/list",payload:{args:{}}}:{}};
      sockets[k].emit("message",Buffer.from(JSON.stringify(msg)),false);
      const reached=type==="open"?opened.length>starts:calls.length>deliveries;
      if(type==="open"&&reached){
        assert.equal(opened.at(-1).peer,peers[k]);
        opened.at(-1).streamId=id;
      }
      if(type!=="open"&&reached)assert.equal(calls.at(-1)[0],before.inbox);
      check.observe("delivered (idsAt "+prev+" "+k+") "+f,reached);
    }
    inputs.push("("+k+",⟨"+f+","+(val===undefined?"none":"some (json "+L(JSON.stringify(val))+")")+"⟩)");
    history.push("("+k+","+f+")");
    for(const [i,conn] of env.connections.entries()){
      const values=calls.filter(([inbox,op])=>op==="item"&&opened.some(o=>o.inbox===inbox&&o.peer===peers[i]))
        .map(([inbox,,v])=>[opened.find(o=>o.inbox===inbox).streamId,v!==undefined,v??null]);
      check.observe("itemView (received "+i+" (fun _ => []) ["+inputs.join(",")+"]) == json "+L(JSON.stringify(values)),true);
      check.observe("(idsAt ["+history.join(",")+"] "+i+").toArray",Array.from(conn.streams.keys()).reverse());
    }
  }
  sockets.forEach(s=>s.destroy());
  await Promise.all(env.mux.connections);
  assert.deepEqual(env.errors,[]);
}
(async()=>{await middlewareCases();await admissionCases();await ordinaryCases();await resourceCases();await trace();
  console.log("Mux source observations:",check.write());})().catch(e=>{console.error(e);process.exitCode=1;});
