// The original gateway registration, projection, reply decoder and delivery settlement.
module.exports = function gatewayFixture(compiler,dsh) {
  const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const names=(tree,ids,env={})=>load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
  const protocol=file("api/gateway/src/stream-protocol.ts"), gwFile=file("api/gateway/src/index.ts");
  const lossless=names(file("typert/protocol/src/json-value.ts"),["isRemoteJsonValue","visitJsonValue"]);
  const codecs=names(protocol,["projectRemoteEventRequest","isPlainRecord","isRecord","parseRemoteEventResult","exactKeys",
    "isRemoteEventAgentId","isRemoteEventId","isRemoteEventClientId","validId","parseRemoteEventRejection","hasOnlyKeys"],lossless);
  const err={TypertGatewayError:Error};
  const gwHelpers=names(gwFile,["assertRemoteEventName","assertPeerLive","requireInteractions",
    "parseRemoteEventResultPayload","isObject","isPlainObject"],{...codecs,...err});
  return randomUUID => {
    return methods(gwFile,["startRemoteEvent","deliverRemoteEvent","dispatchRpc","receiveRemoteEventResult",
      "removeRemoteEventDelivery","removeRemoteEventClient","settleRemoteEvent","cancelRemoteEvent","finishRemoteEvent"],{
      ...gwHelpers,...codecs,...err,randomUUID,
      REMOTE_EVENT_RESULT_ENDPOINT:"answer",rpcFailure:e=>({ok:false,error:e}),restoreRemoteEventRejection:()=>Error("fixture")
    });
  };
};
