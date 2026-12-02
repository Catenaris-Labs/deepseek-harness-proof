// Lower the branch predicates at the /api call boundary, retaining the exact
// success arguments. Network, URL parsing and service lookup are sampled inputs.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,call,field,write,writeData}) {
  const rpc=dsh("client/connection/src/rpc-host.ts");
  const mount=dsh("client/connection/src/index.ts");
  const bridge=decl(dsh("client/connection/src/http-bridge.ts"),"bridge");
  const gateway=dsh("api/gateway/src/index.ts");
  const getText=n=>n.getText();
  const args=c=>c.arguments.map(getText);
  const guards=[];
  function guard(name,params,condition,subs) {
    let expr=condition.getText();
    for(const [from,to] of Object.entries(subs)){
      assert.ok(expr.includes(from),from);
      expr=expr.replaceAll(from,to);
    }
    guards.push("function "+name+"("+params+"): boolean { return "+expr+"; }");
  }
  const route=decl(mount,"route").initializer;
  assert.equal(field(route,"auth").text,"required");
  assert.equal(field(route,"path").getText(),"API_PATH");
  assert.equal(field(route,"kind").text,"prefix");
  const mountBody=field(route,"handler").body.statements;
  guard("httpMountStops","peerMissing: boolean, responseGone: boolean",mountBody[0].expression,
    {"peer === undefined":"peerMissing","res.destroyed":"responseGone"});
  assert.equal(mountBody[0].thenStatement.getText(),"return");
  assert.deepEqual(args(call(mountBody[1],"bridge")),["req","res","fetchHandler","peer","maxRequestBodyBytes"]);
  assert.deepEqual(args(call(bridge,"apiHandler.fetch")),["request","peer"]);
  const bodyBranch=only(bridge,n=>ts.isIfStatement(n)&&n.expression.getText()==="bodyMode === 'buffered'");
  const oversize=only(bodyBranch,n=>ts.isIfStatement(n)&&n.expression.getText()==="received > maxRequestBodyBytes");
  const declared=only(bodyBranch,n=>ts.isIfStatement(n)&&n.expression.getText().includes("Number(declaredLength) >"));
  assert.equal(declared.thenStatement.statements.at(-1).getText(),"return");
  assert.equal(oversize.thenStatement.statements.at(-1).getText(),"return");
  assert.ok(bodyBranch.getText().includes("received += buffer.byteLength"));
  guard("httpOverBudget","received: number, maxBytes: number",oversize.expression,{"maxRequestBodyBytes":"maxBytes"});

  const shared=decl(rpc,"createSharedFetchHandler").body.statements[0].expression;
  const fetch=field(shared,"fetch").body.statements;
  const exact=fetch[2], unmatched=fetch[5];
  assert.equal(fetch[1].declarationList.declarations[0].initializer.getText(),"this.fetchRoutes.get(pathname)");
  assert.equal(exact.expression.getText(),"route?.methods.has(request.method) === true");
  guard("httpNotOwner","role: string",exact.thenStatement.statements[0].expression,{"peer.principal.kind":"role"});
  assert.deepEqual(args(call(exact,"route.fetch")),["request"]);
  assert.deepEqual(args(call(fetch[6],"interceptor.fetchHandler.fetch")),["request","peer"]);
  guard("httpNoInterceptor","noEndpoint: boolean, noInterceptor: boolean, matched: boolean",unmatched.expression,
    {"endpoint === undefined":"noEndpoint","interceptor === undefined":"noInterceptor","interceptor.matches(endpoint)":"matched"});
  const wire=only(decl(rpc,"rpcFetchHandler"),n=>ts.isMethodDeclaration(n)&&n.name.text==="fetch");
  const checks=wire.body.statements.filter(ts.isIfStatement);
  assert.equal(checks.length,4);
  guard("httpWrongMethod","verb: string, noEndpoint: boolean",checks[0].expression,{"request.method":"verb","endpoint === undefined":"noEndpoint"});
  guard("httpWrongMedia","media: string",checks[1].expression,{"mediaType":"media"});
  guard("httpMethodMismatch","declared: string, endpoint: string",checks[3].expression,{"message.method":"declared"});
  assert.equal(checks[2].expression.getText(),"!envelope.success");
  assert.equal(decl(wire,"mediaType").initializer.getText(),"request.headers.get('content-type')?.split(';', 1)[0]?.trim().toLowerCase()");
  assert.equal(call(wire,"clientRequestSchema.safeParse").arguments[0].getText(),"body");
  assert.deepEqual(args(call(wire,"handler")),["endpoint","message.payload","request.signal","peer"]);
  const intercept=call(gateway,"connectionCtx.connection.rpc.intercept");
  assert.equal(intercept.arguments[0].text,"/api");
  assert.equal(intercept.arguments[1].body.getText(),"this.claimsEndpoint(endpoint)");
  assert.deepEqual(args(call(intercept,"this.dispatchRpc")),["endpoint","payload","signal","peer"]);
  const normal=decl(gateway,"dispatchRpc");
  assert.equal(normal.body.statements[0].expression.getText(),"endpoint === REMOTE_EVENT_RESULT_ENDPOINT");
  assert.deepEqual(args(call(normal,"this.invokeRpc")),["endpoint","payload","signal","peer"]);
  assert.deepEqual(args(call(decl(gateway,"invokeRpc"),"remoteRequest")),["endpoint","payload","signal","peer"]);
  const request=decl(gateway,"remoteRequest");
  assert.deepEqual(args(call(request,"assertPeerLive")),["peer","endpoint"]);
  assert.equal(request.body.statements.at(-1).expression.getText(),"{ namespace, method, args: payload.args, signal, peer }");
  const badPayload=request.body.statements.filter(ts.isIfStatement)[1].expression;
  guard("httpBadPayload","obj: boolean, plain: boolean, oneKey: boolean, hasArgs: boolean, argObj: boolean, argPlain: boolean",badPayload,{
    "isObject(payload)":"obj","isPlainObject(payload)":"plain","Reflect.ownKeys(payload).length !== 1":"!oneKey",
    "Object.hasOwn(payload, 'args')":"hasArgs","isObject(payload.args)":"argObj","isPlainObject(payload.args)":"argPlain"});
  const exactArgs=decl(gateway,"assertExactArguments"), validated=decl(gateway,"validateArguments");
  const missingSource=only(decl(exactArgs,"acceptsMissing"),n=>ts.isCallExpression(n)&&n.expression.name?.text==="filter").arguments[0].body;
  guard("httpMayOmit","source: string, acceptsUndefined: boolean, mode: string",missingSource,{
    "parameter.source":"source","parameter.acceptsUndefined === true":"acceptsUndefined","parameter.codec.mode":"mode"});
  assert.equal(decl(exactArgs,"actual").initializer.getText(),"Reflect.ownKeys(args)");
  assert.equal(decl(exactArgs,"missing").initializer.getText(),"[...expected].filter(key => !Object.hasOwn(args, key) && !acceptsMissing.has(key))");
  const loop=only(validated,ts.isForOfStatement);
  assert.equal(loop.expression.getText(),"descriptor.parameters");
  assert.equal(loop.statement.statements[0].getText(),"if (!Object.hasOwn(args, parameter.wire)) continue");
  const pair=call(loop,"entries.push").arguments[0].elements;
  assert.equal(pair[0].getText(),"parameter.wire");
  assert.equal(pair[1].condition.getText(),"parameter.source === 'json'");
  assert.equal(pair[1].whenTrue.getText(),"decode(parameter.codec, value, endpoint, parameter.wire)");
  assert.equal(pair[1].whenFalse.getText(),"value");
  assert.equal(validated.body.statements.at(-1).expression.getText(),"Object.fromEntries(entries)");
  const codecBranch = only(decl(gateway,"decode"),n=>ts.isIfStatement(n)&&n.expression.getText()==="codec.mode === 'strict'");
  guard("httpStrictCodec","mode: string",codecBranch.expression,{"codec.mode":"mode"});
  assert.equal(codecBranch.thenStatement.statements[0].getText(),"value = codec.create().parse(value)");
  const prep=decl(gateway,"prepareInvocation");
  const access=call(prep,"this.ctx.remoteAccess.decide"), requestData=access.arguments[0];
  assert.deepEqual(["principal","action","args"].map(k=>field(requestData,k).getText()),
    ["request.peer.principal","`${descriptor.namespace}/${descriptor.method}`","validated"]);
  assert.ok(access.end<call(prep,"this.resolveReceiverContext").pos);
  const schema=dsh("client/connection/src/rpc-schema.ts");
  const fields=call(decl(schema,"clientRequestSchema"),"z.object").arguments[0].properties;
  assert.deepEqual(fields.map(n=>[n.name.text,n.initializer.getText()]),[
    ["type","z.literal('client-request')"],["rpcId","rpcIdSchema"],["method","z.string()"],["payload","z.unknown()"]]);
  assert.equal(decl(rpc,"ENDPOINT_SEGMENT_PATTERN").initializer.getText(),"/^[A-Za-z0-9_$.-]+$/");
  const endpoint=decl(rpc,"endpointFromPath");
  assert.ok(endpoint.getText().includes("segment === '' || segment === '.' || segment === '..' || !ENDPOINT_SEGMENT_PATTERN.test(segment)"));
  assert.equal(decl(endpoint,"segments").initializer.getText(),"endpoint.split('/')");
  const prefix=decl(dsh("client/connection/src/api-path.ts"),"API_PATH").initializer.text;
  const special=decl(dsh("api/gateway/src/stream-protocol.ts"),"REMOTE_EVENT_RESULT_ENDPOINT").initializer.text;
  const claims=decl(gateway,"claimsEndpoint").body.statements;
  assert.deepEqual(claims.slice(0,4).filter(ts.isIfStatement).map(n=>n.thenStatement.getText()),["return true","return false","return true"]);
  assert.equal(claims[3].expression.getText(),"this.ctx.typert.local.get(endpoint) !== undefined || this.ctx.typert.local.hasSeen(endpoint)");
  assert.equal(claims.at(-1).expression.getText(),"this.srcClaims.has(endpoint)");
  // Translate the ordered if/return statements of both fetch handlers. A
  // throw from request.json() is represented by the failed read; observation
  // stops on entry to handler, before a possible failure inside that handler.
  const condition=new Map([
    [exact.expression,"hasExact"],[exact.thenStatement.statements[0].expression,"httpNotOwner(role)"],
    [unmatched.expression,"httpNoInterceptor(noEndpoint,noInterceptor,claimed)"],
    [checks[0].expression,"httpWrongMethod(verb,noEndpoint)"],
    [checks[1].expression,"httpWrongMedia(media)"],[checks[2].expression,"!decoded"],
    [checks[3].expression,"httpMethodMismatch(declared,endpoint)"],
  ]);
  const textOf=n=>n.getText();
  const computation=new Set(["pathname","route","endpoint","interceptor","mediaType","body","envelope","message"]);
  const deniedReturns=new Set([exact.thenStatement.statements[0].thenStatement,unmatched.thenStatement.statements[0],
    ...checks.map(c=>c.thenStatement.statements[0])]);
  function emit(stmt){
    if(ts.isBlock(stmt))return "{"+stmt.statements.map(emit).join("\n")+"}";
    if(ts.isIfStatement(stmt)){
      const test=condition.get(stmt.expression);
      assert.ok(test && !stmt.elseStatement,textOf(stmt));
      return "if ("+test+") "+(ts.isBlock(stmt.thenStatement)?emit(stmt.thenStatement):"{"+emit(stmt.thenStatement)+"}");
    }
    if(ts.isVariableStatement(stmt)){
      assert.ok(stmt.declarationList.declarations.every(v=>computation.has(v.name.getText())));
      return "";
    }
    if(ts.isTryStatement(stmt)){
      const body=stmt.tryBlock;
      if(body.statements[0].getText()==="body = await request.json()"){
        assert.ok(ts.isReturnStatement(stmt.catchClause.block.statements[0]));
        return 'if (!parsed) { return "stop"; }';
      }
      assert.deepEqual(args(call(body,"handler")),["endpoint","message.payload","request.signal","peer"]);
      return 'return "rpc";';
    }
    assert.ok(ts.isReturnStatement(stmt),textOf(stmt));
    if(deniedReturns.has(stmt))return 'return "stop";';
    if(stmt.expression.expression.getText()==="route.fetch")return 'return "exact";';
    assert.equal(stmt.expression.expression.getText(),"interceptor.fetchHandler.fetch");
    return wire.body.statements.map(emit).join("\n");
  }
  guards.push("function httpRouteStage(hasExact: boolean, role: string, noEndpoint: boolean, noInterceptor: boolean, claimed: boolean, verb: string, media: string, parsed: boolean, decoded: boolean, declared: string, endpoint: string): string {"+
    fetch.map(emit).join("\n")+"}");
  write(guards.join("\n")+"\n");
  writeData("namespace HarnessSecurity.HttpNames\ndef apiPrefix := "+JSON.stringify(prefix)+
    "\ndef eventResult := "+JSON.stringify(special)+"\nend HarnessSecurity.HttpNames\n");
};
