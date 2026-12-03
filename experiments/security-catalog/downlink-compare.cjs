// Observe WebSocket.send on in-memory sockets. The pinned connection retains
// its own promise chains, flow control, stream pump and serialization.
const assert = require("node:assert/strict");
const {EventEmitter} = require("node:events");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,only,decl} = require("../lemmascript-catalog/source.cjs")(compiler);
const {gateway,peer,Deque,endpoint} = require("./event-source-fixture.cjs")(compiler,dsh);
const {Policy} = require("./gateway-fixture.cjs")(compiler,dsh);
const {literal:L,oracle} = require("./oracle.cjs");
const ws=file("api/gateway/src/stream-server.ts");
const cls=k=>only(ws,n=>ts.isClassDeclaration(n)&&n.name.text===k).getText();
const Inbox=load(cls("UplinkInbox"),"UplinkInbox",{Deque});
const protocol=file("api/gateway/src/stream-protocol.ts");
const parse=load(declarations(protocol,["parseMessage","exactKeys","isRecord","validId","parseRemoteStreamClientMessage","parseRemoteStreamServerMessage"]),
  "({parseRemoteStreamClientMessage,parseRemoteStreamServerMessage})");
const rawText=load(declarations(ws,["rawText"]),"rawText");
const browser=file("api/gateway/src/client/stream-client.ts");
const clientInbox=only(browser,n=>ts.isClassDeclaration(n)&&n.name.text==="StreamInbox");
const StreamInbox=load(clientInbox.getText(),"StreamInbox",{Deque});
const clientClass=only(browser,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteStreamMuxClient");
const Client=load(clientClass.getText(),"RemoteStreamMuxClient",{...parse,StreamInbox,REMOTE_STREAM_MUX_PATH:decl(protocol,"REMOTE_STREAM_MUX_PATH").initializer.text,randomUUID:()=>"shared",
  RemoteStreamCarrierError:Error,RemoteError:Error,isRemoteStreamCarrierFailure:()=>true});
function browserSocket(send){
  const s=Object.assign(new EventTarget(),{readyState:1,send,close(){this.readyState=3;this.dispatchEvent(new Event("close"));}});
  s.deliver=data=>s.dispatchEvent(Object.assign(new Event("message"),{data}));
  return s;
}
const Connection=load(cls("RemoteStreamMuxConnection"),"RemoteStreamMuxConnection",{
  ...parse,rawText,WebSocket:{OPEN:1},UplinkInbox:Inbox,remoteErrorOf:()=>undefined});
const bindPeer=load(declarations(ws,["bindPeer"]),"bindPeer");
const registration=decl(decl(file("api/gateway/src/index.ts"),"listen"),"mux").initializer.arguments[0];
const opener=load("function get(){return "+registration.getText()+"}","get");
const tick=()=>new Promise(r=>setImmediate(r));
const json=v=>"(json "+L(JSON.stringify(v))+")";
const value=v=>v===undefined?"none":"(some "+json(v)+")";
const list=xs=>"["+xs.join(",")+"]";
const defs=["open Downlink Lean","private def json (s : String) := (Json.parse s).toOption.getD Json.null",
  'private def grant (yes : Bool) : EventFeed.Access := {kindNow := "member",available := true,permissions := fun _ _ => if yes then some [⟨"global","",#["event:changed"],false,false,"allow"⟩] else some []}',
  'private def notify (id : String) (allowed stopped : Bool) (args : Array Json) := notificationOp ⟨"fixture",0,false⟩ id (.broadcast ⟨"changed",args,[]⟩ (grant allowed) false false stopped false)',
  'private def burstOutput (ticks : List NotificationTrace.Tick) := Json.arr (writes ⟨[],false⟩ (NotificationTrace.compile ⟨"member",0,false⟩ "shared" ⟨[],false⟩ ticks)).toArray',
  'private def arrival (yes : Bool) (args : Array Json) : NotificationTrace.Tick := .publish ⟨"changed",args,[]⟩ (grant yes) false',
  'private def sample (socket : Nat) : ClientRead := ⟨some socket,fun id => if id == "shared" then some 1 else none,fun _ => true,fun _ => false⟩',
  'private def output (s : List (Nat × Op Json)) (n : Nat) := Json.arr (addressed n (network (fun _ => ⟨[],false⟩) s)).toArray'];
const check=oracle(out,"DownlinkObservations","NotificationTrace",defs);
function socket(auto){
  return Object.assign(new EventEmitter(),{readyState:1,bufferedAmount:0,log:[],callbacks:[],
    send(text,opts,cb){this.log.push(JSON.parse(text));this.deliver?.(text);if(auto)cb();else this.callbacks.push(cb);},
    close(){if(this.readyState!==3){this.readyState=3;this.emit("close");}}});
}
function connection(sock,open){
  return new Connection(sock,open,()=>({code:"fixture",message:"test"}),16384,16384,false,()=>{});
}
async function buffered(){
  for(const reject of [true,false])for(const close of [true,false]){
    const socks=[socket(false),socket(false)], conns=socks.map(s=>connection(s,()=>[]));
    const ops=[], writes=[];
    function queue(i,frame,term){
      const r=conns[i].send(frame).then(()=>true,()=>false);writes.push(r);
      ops.push("("+i+",.put (some ("+term+")))");
    }
    function observe(){for(const [i,s] of socks.entries())check.observe("output "+list(ops)+" "+i+" == "+json(s.log),true);}
    queue(0,{type:"item",streamId:"s",value:null},'DownlinkWire.item "s" (some Json.null)');
    queue(1,{type:"item",streamId:"s",value:"local"},'DownlinkWire.item "s" (some (toJson "local"))');
    queue(0,{type:"item",streamId:"t",value:undefined},'DownlinkWire.item "t" none');
    const cycle={};cycle.value=cycle;
    assert.throws(()=>conns[0].send({type:"item",streamId:"t",value:cycle}));
    ops.push("(0,.put none)");
    queue(0,{type:"end",streamId:"s"},'DownlinkWire.finish "s"');
    await tick();ops.push("(0,.start true)","(1,.start true)");observe();
    socks[1].callbacks.shift()();ops.push("(1,.release)");
    if(close)socks[0].close();
    socks[0].callbacks.shift()(reject?Error("fixture callback rejected"):undefined);
    ops.push("(0,.release)","(0,.start "+!close+")");
    await tick();if(close)ops.push("(0,.start false)");observe();
    if(!close){
      socks[0].callbacks.shift()();ops.push("(0,.release)","(0,.start true)");await tick();observe();
      socks[0].callbacks.shift()();
    }
    assert.deepEqual(await Promise.all(writes),[!reject,true,!close,!close]);
  }
}
async function ordinary(){
  for(const failed of [false,true]){
    const sock=socket(true),c=connection(sock,async()=> (async function*(){
      yield "first";yield undefined;yield null;yield {row:["✓",2]};
      if(failed)throw Error("fixture source ended");
    })());
    c.openStream({streamId:"local",endpoint:"catalog/list",payload:{args:{}}});
    await c.streams.get("local").done;
    const frames=["first",undefined,null,{row:["✓",2]}].map(v=>'DownlinkWire.item "local" '+value(v));
    frames.push(failed?'DownlinkWire.failure "local" '+json({code:"fixture",message:"test"}):'DownlinkWire.finish "local"');
    check.observe("Json.arr #["+frames.join(",")+"] == "+json(sock.log),true);
  }
}
function receiveStages(){
  for(const current of [false,true])for(const found of [false,true])for(const kind of ["item","end","error","noText","noFrame"]){
    const currentSocket=browserSocket(()=>{}), source=current?currentSocket:browserSocket(()=>{});
    let stage="ignore";
    const client=new Client(()=>currentSocket);
    client.socket=currentSocket;
    if(found)client.streams.set("shared",{inbox:{push(){stage="item";},fail(){}},pump:{stop(){stage="terminal";}}});
    client.lost=()=>{stage="fail";};
    const obj={type:kind,streamId:"shared",...kind==="error"?{error:{code:"test",message:"fixture",details:{}}}:{}};
    client.receive(source,kind==="noText"?null:JSON.stringify(obj));
    const parsed=["item","end","error"].includes(kind);
    check.observe("downlinkStage "+[current,kind!=="noText",parsed,found,L(kind)].join(" "),stage);
  }
}
async function browserDelivery(){
  for(const current of [true,false])for(const present of [true,false])for(const failed of [true,false])
    for(const v of [undefined,null,{content:"local"}]){
      const live=browserSocket(()=>{}),old=browserSocket(()=>{}),client=new Client(()=>live);
      client.start();live.dispatchEvent(new Event("open"));
      const stop=new AbortController(),iter=client.open(endpoint,{args:{}},stop.signal);
      let seen, failure;
      const event=iter.next().then(r=>{seen=[r.value!==undefined,r.value??null];},e=>{failure=e;});
      await tick();
      if(failure)throw failure;
      const id=present?"shared":"other";
      if(failed)client.streams.get("shared").inbox.fail(Error("completed fixture"));
      client.receive(current?live:old,JSON.stringify({type:"item",streamId:id,value:v}));
      await tick();
      const term='clientValueFromAst ⟨some 0,fun k => if k == "shared" then some 1 else none,fun _ => '+!failed+
        ',fun _ => false⟩ '+(current?0:1)+' (DownlinkWire.item '+L(id)+' '+value(v)+')';
      check.observe('('+term+' |>.map (fun (_,w) => Json.arr #[toJson w.isSome,w.getD Json.null])).getD Json.null == '+json(seen??null),true);
      stop.abort();await event;await iter.return();await client.close();
    }
}
async function stock(){
  for(const granted of [[true,false],[false,true],[true,true],[false,false]]){
    const g=gateway(["first","second"]), peers=[peer("member"),peer("member")],socks=peers.map(()=>socket(true));
    const policy=new Policy();g.ctx.remoteAccess=policy;
    policy.policies=new Map([["member",{policy:{bindings:principal=>{
      const i=peers.findIndex(p=>p.principal===principal);
      assert.ok(i>=0);
      return granted[i]?[{resource:{kind:"global"},role:{actions:["event:changed"]}}]:[];
    }}}]]);
    const Server=methods(ws,["handleUpgrade"],{RemoteStreamMuxConnection:Connection,bindPeer});
    const server=Object.assign(new Server(),{connections:new Set(),missedHeartbeats:new Map(),
      streamInboxBytes:16384,streamOutboxBytes:16384,startHeartbeat(){},open:opener.call(g),
      server:{handleUpgrade(_r,s,_h,next){next(s);}}});
    const browsers=[], iterators=[], userValues=[[],[]];
    for(const [i,p] of peers.entries()){
      p.ctx={effect:fn=>fn()};
      server.handleUpgrade({},socks[i],Buffer.alloc(0),p);
      const end=browserSocket(data=>socks[i].emit("message",Buffer.from(data),false));
      socks[i].deliver=end.deliver;
      const client=new Client(()=>end);
      client.start();end.dispatchEvent(new Event("open"));
      const iter=client.open(endpoint,{args:{}},new AbortController().signal);
      const first=await iter.next();
      assert.equal(first.value.clientId,i?"second":"first");
      browsers.push(client);iterators.push(iter);
    }
    const readyIds=["first","second"],ops=[];
    function observe(){for(const [i,s] of socks.entries())check.observe("output "+list(ops)+" "+i+" == "+json(s.log),true);}
    for(const [i,id] of readyIds.entries()){
      const first='DownlinkWire.item "shared" (some '+json({type:"ready",clientId:id,host:"local"})+')';
      ops.push("("+i+",.put (some ("+first+")))","("+i+",.start true)","("+i+",.release)");
    }
    observe();
    for(const v of ["public",{tag:"scoped"}]){
      g.broadcastRemoteEvent({event:"changed",args:[v]});
      await tick();
      for(const [i,allow] of granted.entries())
        ops.push("("+i+',notify "shared" '+allow+" false #["+json(v)+"])","("+i+",.start true)","("+i+",.release)");
      observe();
      for(const [i,allow] of granted.entries()){
        if(allow){
          const row=await iterators[i].next();
          assert.equal(row.done,false);userValues[i].push(row.value);
        }
        const clientTerm='(addressed '+i+' (network (fun _ => ⟨[],false⟩) '+list(ops)+')).drop 1';
        check.observe('Json.arr (('+clientTerm+').filterMap (fun j => ((clientValueFromAst (sample '+i+') '+i+' j).bind (fun x => x.2)))).toArray == '+
          json(userValues[i]),true);
      }
    }
    g.remoteEvents.lifetime.abort();await tick();
    for(let i=0;i<2;i++)ops.push("("+i+',.put (some (DownlinkWire.finish "shared")))','('+i+',.start true)','('+i+',.release)');
    observe();
    for(const iter of iterators)assert.equal((await iter.next()).done,true);
    await Promise.all(browsers.map(c=>c.close()));
    socks.forEach(s=>s.close());await Promise.all(server.connections);
    assert.equal(g.remoteEventClients.size,0);
  }
}
async function bursts(){
  for(const cancel of [true,false]){
    const g=gateway(["member"]),p=peer("member"),sock=socket(false),policy=new Policy();
    let grant=true;
    policy.policies=new Map([["member",{policy:{bindings:person=>{
      assert.equal(person,p.principal);
      return grant?[{resource:{kind:"global"},role:{actions:["event:changed"]}}]:[];
    }}}]]);
    g.ctx.remoteAccess=policy;
    const c=new Connection(sock,(ep,data,up,control,win)=>g.openWireStream(ep,data,up,p,control.signal,control,win),
      ()=>({code:"fixture",message:"fixture",details:{}}),16384,0,false,()=>{});
    c.openStream({streamId:"shared",endpoint,payload:{args:{}}});
    await tick();assert.equal(sock.log[0].value.type,"ready");sock.callbacks.shift()();await tick();
    const sent=[];
    function observe(){
      check.observe("burstOutput "+list(sent)+" == "+json(sock.log.slice(1)),true);
    }
    for(const [i,allow] of [true,true,false,true,false].entries()){
      grant=allow;
      g.broadcastRemoteEvent({event:"changed",args:[i]});
      sent.push("arrival "+allow+" #["+json(i)+"]");
      await tick();
      if(i===0)sent.push(".take false false",".start true");
      observe();
    }
    if(cancel)g.remoteEvents.lifetime.abort();
    for(let i=0;i<(cancel?1:3);i++){
      sock.callbacks.shift()();sent.push(".release");await tick();
      if(!cancel&&i<2)sent.push(".take false false",".start true");
      if(cancel){sent.push(".take true false",'.external (DownlinkWire.finish "shared")',".start true");}
      observe();
    }
    if(!cancel){
      g.remoteEvents.lifetime.abort();await tick();
      sent.push(".take true false",'.external (DownlinkWire.finish "shared")',".start true");observe();
    }
    const done=c.streams.get("shared").done;
    sock.callbacks.shift()();await done;sock.close();
  }
}
// Pending fixture promises alone do not keep Node alive. A deadlocked generator
// must fail the differential run instead of leaving an older oracle on disk.
const watchdog=setTimeout(()=>{throw Error("in-memory downlink fixture did not settle");},15000);
(async()=>{await buffered();await ordinary();receiveStages();await browserDelivery();await stock();await bursts();console.log("Downlink source observations:",check.write());})()
  .catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>clearTimeout(watchdog));
