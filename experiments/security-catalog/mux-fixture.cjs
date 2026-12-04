// The same pinned server pump, parser, browser inbox and WebSocket client are
// used by the account and event delivery oracles.
module.exports=function muxFixture(compiler,dsh,Deque,{randomUUID=()=>"shared",RemoteError=Error,remoteErrorOf=()=>undefined}={}){
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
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
  const queueClass=only(browser,n=>ts.isClassDeclaration(n)&&n.name.text==="ClientUplinkQueue");
  const ClientUplinkQueue=load(declarations(browser,["UPLINK_DONE"])+"\n"+queueClass.getText(),"ClientUplinkQueue",{Deque});
  const carrier=load(declarations(browser,["REMOTE_STREAM_CARRIER_CODE","isRemoteStreamCarrierFailure"])+"\n"+
    only(browser,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteStreamCarrierError").getText(),
    "({RemoteStreamCarrierError,isRemoteStreamCarrierFailure})",{remoteErrorOf});
  const Client=load(clientClass.getText(),"RemoteStreamMuxClient",{...parse,StreamInbox,ClientUplinkQueue,REMOTE_STREAM_MUX_PATH:decl(protocol,"REMOTE_STREAM_MUX_PATH").initializer.text,randomUUID,
    ...carrier,RemoteError});
  function browserSocket(send){
    const s=Object.assign(new EventTarget(),{readyState:1,send,close(){this.readyState=3;this.dispatchEvent(new Event("close"));}});
    s.deliver=data=>s.dispatchEvent(Object.assign(new Event("message"),{data}));
    return s;
  }
  const Connection=load(cls("RemoteStreamMuxConnection"),"RemoteStreamMuxConnection",{
    ...parse,rawText,WebSocket:{OPEN:1},UplinkInbox:Inbox,remoteErrorOf});
  return {ws,Client,browserSocket,Connection,ClientUplinkQueue};
};
