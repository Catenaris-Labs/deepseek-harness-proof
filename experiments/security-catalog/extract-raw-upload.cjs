const assert=require("node:assert/strict");
module.exports=function({ts,dsh,decl,only,call,lower,write}) {
  const tree=dsh("client/file-upload/src/index.ts"), http=dsh("client/file-upload/src/http-route.ts");
  const handler=decl(http,"handleFileUploadHttp"), compact=n=>n.getText().replace(/\s+/g,"");
  const fn=[],add=(n,args,t,body)=>fn.push("function "+n+"("+args+"): "+t+" { return "+body+"; }");
  const registered=call(tree,"ctx.connection.fetch.register").arguments[0];
  assert.equal(compact(registered),"{path:FILE_UPLOAD_PATH,methods:['POST'],requestBody:'streaming',fetch:request=>handleFileUploadHttp(this,request),}");
  add("ruPath","","string",decl(dsh("client/file-upload/src/protocol.ts"),"FILE_UPLOAD_PATH").initializer.getText());
  const guards=handler.body.statements.filter(ts.isIfStatement);
  add("ruWrongVerb","verb: string","boolean",lower(guards[0].expression,{"request.method":"verb"}));
  add("ruWrongMedia","media: string","boolean",lower(guards[1].expression,{"mediaType":"media"}));
  add("ruNoSession","absent: boolean, sid: string","boolean",lower(guards[2].expression,{"sessionId === null":"absent","sessionId === ''":"sid === ''"}));
  for(const [v,field] of [["sessionId","sessionId"],["name","name"],["imageMediaType","mediaType"]]) {
    assert.equal(call(decl(handler,v),"url.searchParams.get").arguments[0].text,field);
  }
  assert.equal(compact(decl(handler,"mediaType").initializer),"request.headers.get('content-type')?.split(';',1)[0]?.trim().toLowerCase()");
  const choice=only(handler,n=>ts.isConditionalExpression(n)&&n.condition.getText()==="imageMediaType === undefined");
  assert.equal(compact(choice.whenTrue),"awaitservice.uploadStream(upload)");
  assert.equal(compact(choice.whenFalse),"awaitservice.uploadImageStream({...upload,mediaType:imageMediaType})");
  const upload=decl(tree,"uploadStream"), image=decl(tree,"uploadImageStream"),stage=decl(tree,"stage");
  for(const method of [upload,image]){
    assert.equal(compact(decl(method,"agent").initializer),"awaitthis.resolveAgent(request.sessionId)");
    assert.ok(call(method,"this.store").end<call(method,"this.stage").pos);
  }
  assert.equal(compact(call(upload,"this.ctx.attachments.saveFileStream").arguments[0]),
    "{data:request.data,...(request.signal===undefined?{}:{signal:request.signal}),...(request.name===undefined?{}:{name:request.name}),}");
  assert.equal(compact(call(image,"Math.min")),"Math.min(limits.maxImageBytes,limits.maxMessageImageBytes)");
  const imageStore=call(image,"this.store").arguments[1].body.statements;
  assert.equal(compact(imageStore[1]),"request.signal?.throwIfAborted()");
  assert.equal(compact(imageStore[3]),"request.signal?.throwIfAborted()");
  assert.ok(call(imageStore[2],"this.ctx.attachments.saveImages"));
  const budget=only(decl(tree,"readAtMost"),ts.isIfStatement);
  add("ruTooLarge","length: number, limit: number","boolean",budget.expression.getText());
  const ordinary=decl(tree,"assertOrdinaryAgent").body.statements[0];
  add("ruSubagent","origin: string","boolean",lower(ordinary.expression,{"agent.session.header.origin":"origin"}));
  assert.ok(call(decl(tree,"store"),"this.assertOrdinaryAgent").end<call(decl(tree,"store"),"save").pos);
  assert.equal(compact(stage.body.statements[0].expression),"this.ctx.agents.get(agent.id)!==agent");
  assert.equal(compact(call(stage,"this.stagedFiles.get").arguments[0]),"agent.session");
  assert.equal(compact(call(stage,"staged.set")),"staged.set(receiptId,{attachment})");
  assert.equal(compact(only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="resolve").body.statements[0]),"returnthis.stagedFiles.get(agent.session)?.get(receiptId)?.attachment");
  write(fn.join("\n")+"\n");
};
