const assert=require("node:assert/strict"),path=require("node:path"),{createRequire}=require("node:module");
module.exports=function gatewayRuntime(compiler,dsh){
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const zreq=createRequire(path.resolve(dsh,"packages/api/gateway/package.json"));
  const zod=process.env.DSH_ZOD_ROOT||"zod";
  assert.equal(zreq(path.join(zod,"package.json")).version,"4.6.6");
  const z=zreq(zod).z;
  const gw=file("api/gateway/src/index.ts"), ui=file("api/gateway/src/client/index.ts"),
    errSrc=file("typert/protocol/src/remote-error.ts");
  const cls=(src,n)=>src.statements.find(x=>x.name?.text===n).getText();
  const HarnessError=load(cls(file("util/error/src/index.ts"),"HarnessError"),"HarnessError");
  const {RemoteError,remoteErrorOf}=load(cls(errSrc,"RemoteError")+"\n"+declarations(errSrc,["remoteErrorOf"]),
    "({RemoteError,remoteErrorOf})",{HarnessError});
  const proto=file("typert/protocol/src/index.ts");
  const decls=["TYPERT_REMOTE_SEGMENT_PATTERN","isTypertRemoteSegment","REMOTE_OPTION_KEYS","REMOTE_METHOD_DESCRIPTOR",
    "markerOptions","resourceReaders","remoteDecorator","remoteMethods","readRemoteMethodDescriptor",
    "addMarkerInitializer","mark","sameInvocation","validateName"];
  const remote=only(proto,n=>ts.isFunctionDeclaration(n)&&n.name?.text==="Remote"&&!!n.body);
  const {Remote,remoteMethods}=load(declarations(proto,decls)+"\n"+remote.getText(),"({Remote,remoteMethods})");
  const helpers=["isObject","isPlainObject","assertJsonValue","remoteRequest","assertPeerLive","isIterable","cancellableStream",
    "streamAbortFailure","remoteCancelled","rpcFailure","rpcError"];
  helpers.push("endpointOf","methodSignal","assertExactArguments","validateArguments","decode","originalOf",
    "validateBinding","readBinding","releaseUplink","encodeRpcResult","encodeRuntimeResult","methodParameterNames","invalidSignature");
  const TypertGatewayError=load(cls(gw,"TypertGatewayError"),"TypertGatewayError",{RemoteError});
  const gatewayFns=load(declarations(gw,helpers)+"\n"+cls(gw,"GatewayInvocation"),
    "({"+helpers.join(",")+",GatewayInvocation})",{remoteErrorOf,RemoteError,TypertGatewayError,symbols:{original:Symbol()},NEVER_ABORTED_SIGNAL:new AbortController().signal});
  const wireNames=["REMOTE_EVENT_RESULT_ENDPOINT","REMOTE_EVENT_STREAM_ENDPOINT"];
  const wire=load(declarations(file("api/gateway/src/stream-protocol.ts"),wireNames),"({"+wireNames.join(",")+"})");
  const defaults=load(declarations(gw,["SRC_JSON_CODEC","EMPTY_ASYNC_ITERABLE"]),"({SRC_JSON_CODEC,EMPTY_ASYNC_ITERABLE})");
  const resourceFile=file("api/gateway/src/access.ts");
  const callResources=load(declarations(resourceFile,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources");
  const Gateway=methods(gw,["resourceReaders","resolveParameter","openWireStream","openStream","prepareInvocation","resolveReceiverContext","resolveDescriptor","resolveSrcDescriptor","srcDescriptor","invokeRpc","invokePrepared","dispatchRpc"],
    {...gatewayFns,...wire,...defaults,remoteMethods,TypertGatewayError,RemoteError,remoteErrorOf,callResources,NEVER_ABORTED_SIGNAL:new AbortController().signal});
  const browserHelpers=["endpointOf","mountActive","withdrawn","internalFailure","rebuiltFailure","cancelledFailure","carrierFailure"];
  const utils=load(declarations(ui,browserHelpers),"({"+browserHelpers.join(",")+"})",{RemoteError});
  return {Gateway,z,ui,utils,Remote,remoteMethods,TypertGatewayError,gatewayFns,cls,RemoteError,remoteErrorOf};
};
