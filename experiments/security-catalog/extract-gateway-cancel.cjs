const assert=require("node:assert/strict");
module.exports=function({ts,tree,decl,only,call,lower,write}) {
  const signal=decl(tree,"methodSignal"), stream=decl(tree,"cancellableStream");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const [carrier,early,joined,ret]=signal.body.statements;
  assert.equal(compact(carrier),"constcarrier=request.signal");
  assert.equal(compact(early.thenStatement),"returncarrier??NEVER_ABORTED_SIGNAL");
  assert.equal(compact(decl(tree,"NEVER_ABORTED_SIGNAL").initializer),"newAbortController().signal");
  const source=decl(joined,"joined").initializer, list=ret.expression.arguments[0];
  assert.equal(compact(ret.expression.expression),"AbortSignal.any");
  const base=n=>n.getText().replaceAll("control.signal","control");
  assert.equal(compact(list.whenTrue),"[...joined,request.peer.signal]");
  assert.equal(compact(list.whenFalse),"joined");
  const loop=only(stream,ts.isWhileStatement);
  const [test,,protect,winner,clear,done,yieldItem]=loop.statement.statements;
  assert.equal(compact(test.thenStatement),"throwstreamAbortFailure(endpoint,signal.reason)");
  assert.equal(compact(protect),"voidaborted.catch(()=>undefined)");
  assert.equal(compact(winner),"constnext=awaitPromise.race([Promise.resolve(iterator.next()),aborted])");
  assert.equal(compact(clear),"rejectAbort=undefined");
  assert.ok(ts.isReturnStatement(done.thenStatement));
  assert.equal(compact(yieldItem),"yieldnext.value");
  const cleanup=only(stream,ts.isTryStatement).finallyBlock;
  assert.deepEqual(cleanup.statements.map(compact),["rejectAbort=undefined","signal.removeEventListener('abort',onAbort)",
    "awaitinvocation.close()","awaititerator.return?.()"]);
  assert.equal(compact(call(decl(tree,"openStream"),"cancellableStream")),"cancellableStream(source,prepared.endpoint,prepared.invocation)");
  const code=[];
  function fn(name,args,type,body){code.push("function "+name+"("+args+"): "+type+" { return "+body+"; }");}
  fn("gcDirect","uplink: boolean, stream: boolean","boolean",lower(early.expression,{"request.uplink === undefined":"!uplink"}));
  fn("gcJoinBase","absent: boolean, carrier: number, control: number","number[]",
    lower(source.condition,{"carrier === undefined":"absent","control.signal":"control"})+" ? "+base(source.whenTrue)+" : "+base(source.whenFalse));
  fn("gcAddPeer","stream: boolean","boolean",list.condition.getText());
  fn("gcStop","aborted: boolean","boolean",lower(test.expression,{"signal.aborted":"aborted"}));
  fn("gcDone","done: boolean","boolean",lower(done.expression,{"next.done":"done"}));
  write(code.join("\n")+"\n");
};
