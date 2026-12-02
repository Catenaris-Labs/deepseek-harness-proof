// Actual production gateway and policy methods, with in-memory transport dependencies.
module.exports = function gatewayFixture(compiler,dsh) {
  const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const access = file("api/remote-access/src/index.ts");
  const principal = file("typert/protocol/src/principal.ts");
  const raw = file("api/gateway/src/access.ts");
  const callResources = load(declarations(raw,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources");
  const Policy = methods(access, ["decide","evaluate","explain","bindingsOf","allows"],{
    ...load(declarations(access,["ALLOW","NO_ALLOW","POLICY_FAILED","FAILED","ALLOWED","FOLLOW_ACTION","sameResource"]),
      "({ALLOW,NO_ALLOW,POLICY_FAILED,FAILED,ALLOWED,FOLLOW_ACTION,sameResource})"),
    principalOf:load(declarations(principal,["principalOf"]),"principalOf")
  });
  class FixtureError extends Error {
    constructor(code,message) { super(message); this.code=code; }
  }
  const Gateway = methods(file("api/gateway/src/index.ts"),["invoke","invokePrepared","prepareInvocation","stream","openStream"],{
    callResources,endpointOf:(ns,m)=>ns+"/"+m,assertPeerLive(){},remoteCancelled:()=>new FixtureError("gateway/cancelled","fixture cancellation"),assertExactArguments(){},validateArguments:(_,args)=>args,
    methodSignal:req=>req.signal,validateBinding(){},isObject:x=>typeof x === "object" && x !== null,
    RemoteError:FixtureError,TypertGatewayError:FixtureError,EMPTY_ASYNC_ITERABLE:[],SRC_JSON_CODEC:{},
    isIterable:x=>Symbol.iterator in x,cancellableStream:s=>s,
    GatewayInvocation:class {constructor(request,service,peer,signal){Object.assign(this,{request,service,peer,signal});} close(){}}
  });
  return {Policy,Gateway,FixtureError};
};
