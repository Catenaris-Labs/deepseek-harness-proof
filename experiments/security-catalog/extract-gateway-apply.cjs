const assert=require("node:assert/strict");
module.exports=function({ts,tree,decl,only,call,lower,write}) {
  const prepare=decl(tree,"prepareInvocation"), bind=decl(tree,"readBinding"), context=decl(tree,"resolveReceiverContext");
  const param=decl(tree,"resolveParameter"), unary=decl(tree,"invokePrepared"), stream=decl(tree,"openStream");
  const compact=node=>node.getText().replace(/\s+/g,"");
  const fn=[],add=(name,args,type,body)=>fn.push("function "+name+"("+args+"): "+type+" { return "+body+"; }");
  const guard=bind.body.statements[0].expression;
  add("gaBadBinding","object: boolean, sameObject: boolean, service: string, expected: string, text: boolean, ns: string, wanted: string","boolean",
    lower(guard,{"!isObject(value)":"!object","Reflect.get(value, 'service') !== original":"!sameObject",
      "Reflect.get(value, 'serviceKey')":"service","serviceKey":"expected","typeof Reflect.get(value, 'namespace') !== 'string'":"!text",
      "Reflect.get(value, 'namespace')":"ns","namespace !== undefined":"true","!== namespace":"!== wanted"}));
  const mismatch=(method,owner)=>{
    const test=only(method,n=>ts.isIfStatement(n)&&n.expression.getText().includes("provider.wireTypeSymbol"));
    return lower(test.expression,{["provider.wire !== "+owner+".wire"]:"differentWire",
      [owner+".codec.mode"]:"mode",["provider.wireTypeSymbol !== "+owner+".codec.typeSymbol"]:"differentType"});
  };
  assert.equal(mismatch(context,"invocation"),mismatch(param,"parameter"));
  add("gaBadProvider","differentWire: boolean, mode: string, differentType: boolean","boolean",mismatch(param,"parameter"));
  assert.equal(compact(context.body.statements[0]),"if(descriptor.invocation.kind==='direct')returnthis.ctx");
  assert.equal(compact(call(context,"this.ctx.typert.contexts.getHost").arguments[0]),"invocation.context");
  assert.deepEqual(call(context,"decode").arguments.map(compact),["invocation.codec","args[invocation.wire]","endpoint","invocation.wire"]);
  assert.equal(compact(call(context,"provider.resolve").arguments[0]),"identity");
  assert.deepEqual(param.body.statements.slice(0,2).map(compact),["if(!Object.hasOwn(args,parameter.wire))returnundefined",
    "if(parameter.source==='json')returnargs[parameter.wire]"]);
  assert.deepEqual(call(param,"decode").arguments.map(compact),["parameter.codec","args[parameter.wire]","endpoint","parameter.wire"]);
  assert.equal(compact(decl(param,"key").initializer),"parameter.lookup");
  assert.equal(compact(call(param,"this.ctx.typert.lookups.get").arguments[0]),"key");
  assert.equal(compact(call(param,"provider.resolve").arguments[0]),"value");
  assert.equal(compact(decl(prepare,"args").initializer),"awaitPromise.all(descriptor.parameters.map(parameter=>this.resolveParameter(parameter,validated,endpoint)))");
  const view=decl(prepare,"callReceiver"), member=decl(prepare,"implementation"), method=decl(prepare,"method");
  assert.equal(compact(view.initializer),"receiverContext.extend({invocation}).get(descriptor.service)asobject");
  assert.equal(compact(member.initializer),"descriptor.implementation??descriptor.method");
  assert.equal(compact(method.initializer),"Reflect.get(callReceiver,implementation)");
  const invocation=decl(prepare,"invocation").initializer;
  assert.deepEqual(invocation.arguments.slice(0,4).map(compact),["{namespace:request.namespace,method:request.method,args:request.args}","descriptor.service","request.peer","signal"]);
  assert.equal(compact(decl(tree,"invoke").body.statements[0]),
    "returnthis.invokePrepared(awaitthis.prepareInvocation(request,newAbortController()))");
  assert.equal(compact(decl(stream,"prepared").initializer),"awaitthis.prepareInvocation(request,control)");
  const order=[call(prepare,"assertPeerLive"),call(prepare,"this.resolveDescriptor"),call(prepare,"validateArguments"),call(prepare,"this.ctx.remoteAccess.decide"),
    call(prepare,"this.resolveReceiverContext"),call(prepare,"validateBinding"),decl(prepare,"args"),decl(prepare,"signal"),invocation,call(prepare,"args.push"),view,member,method];
  assert.ok(order.every((x,i)=>!i||order[i-1].end<x.pos));
  assert.equal(compact(prepare.body.statements.at(-1).expression),"{endpoint,descriptor,receiver:callReceiver,args,method:methodas(...args:never[])=>unknown,invocation,}");
  for(const [m,name,code] of [[unary,"gaRejectUnary","prepared.descriptor.mode !== undefined"],[stream,"gaRejectStream","prepared.descriptor.mode === undefined"]]){
    const test=only(m,n=>ts.isIfStatement(n)&&n.expression.getText()===code);
    add(name,"streamMode: boolean","boolean",lower(test.expression,{[code]:m===unary?"streamMode":"!streamMode"}));
    const apply=call(m,"Reflect.apply");
    assert.ok(test.end<apply.pos);
    assert.deepEqual(apply.arguments.map(compact),["prepared.method","prepared.receiver","prepared.args"]);
  }
  write(fn.join("\n")+"\n");
};
