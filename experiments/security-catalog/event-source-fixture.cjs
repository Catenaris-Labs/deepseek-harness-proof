const assert = require("node:assert/strict");
module.exports = function eventSourceFixture(compiler,dsh) {
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
  const gw=file("api/gateway/src/index.ts"), raw=file("api/gateway/src/access.ts");
  const classNode=(src,k)=>only(src,n=>ts.isClassDeclaration(n)&&n.name?.text===k);
  const deque=file("util/deque/src/index.ts");
  const Deque=load(declarations(deque,["MIN_CAPACITY"])+"\n"+classNode(deque,"Deque").getText(),"Deque");
  const Queue=load(classNode(gw,"RemoteEventQueue").getText(),"RemoteEventQueue",{Deque});
  const isRemoteJsonValue=load(declarations(file("typert/protocol/src/json-value.ts"),["isRemoteJsonValue","visitJsonValue"]),"isRemoteJsonValue");
  const helpers=load(declarations(gw,["isObject","isPlainObject","requireInteractions","assertPeerLive","assertRemoteEventFrame","assertRemoteEventName"]),
    "({isObject,isPlainObject,requireInteractions,assertPeerLive,assertRemoteEventFrame})",{isRemoteJsonValue,TypertGatewayError:Error});
  const eventResources=load(declarations(raw,["GLOBAL","read","collect","eventResources"]),"eventResources");
  const streamProto=file("api/gateway/src/stream-protocol.ts");
  const releaseUplink=load(declarations(gw,["releaseUplink"]),"releaseUplink");
  const endpoint=decl(streamProto,"REMOTE_EVENT_STREAM_ENDPOINT").initializer.text;
  const ready=load(declarations(streamProto,["REMOTE_EVENT_STREAM_READY"]),"REMOTE_EVENT_STREAM_READY");
  function gateway(draws){
    const issue=()=>{assert.ok(draws.length,"fixture UUID source exhausted");return draws.shift();};
    const Gateway=methods(gw,["openWireStream","openRemoteEvents","broadcastRemoteEvent","removeRemoteEventClient","removeRemoteEventDelivery","deliverRemoteEvent"],
      {...helpers,eventResources,randomUUID:issue,REMOTE_EVENT_STREAM_ENDPOINT:endpoint,REMOTE_EVENT_STREAM_READY:ready,
        RemoteEventQueue:Queue,TypertGatewayError:Error,releaseUplink});
    return Object.assign(new Gateway(),{remoteEventClients:new Map(),pendingRemoteEvents:new Map(),
      remoteEvents:{host:"local",lifetime:new AbortController()},ctx:{}});
  }
  function peer(role,interactions="answer"){
    const lifetime=new AbortController();
    return {id:"same-label",principal:{kind:role,id:"same-label"},interactions,signal:lifetime.signal,lifetime};
  }
  return {gateway,peer,Queue,Deque,endpoint};
};
