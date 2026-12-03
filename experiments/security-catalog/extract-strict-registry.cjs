const assert = require("node:assert/strict");
module.exports = function ({ts,dsh,decl,only,call,lower,write}) {
  const registry=dsh("typert/registry/src/service.ts"), gateway=dsh("api/gateway/src/index.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const store=only(registry,n=>ts.isClassDeclaration(n)&&n.name?.text==="DescriptorStore");
  const method=(owner,name)=>only(owner,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const loops=m=>m.body.statements.filter(ts.isForOfStatement);
  const reg=method(only(registry,n=>ts.isClassDeclaration(n)&&n.name?.text==="TypertRegistry"),"register");
  const valid=call(reg,"this.localStore.validate"), commit=call(reg,"localStore.commit"), drop=call(reg,"localStore.withdraw");
  assert.ok(valid.end<commit.pos&&commit.end<drop.pos);
  assert.deepEqual([valid,commit,drop].map(n=>n.arguments.map(compact)),[["invocations"],["owner","invocations"],["owner","invocations"]]);
  const checks=loops(method(store,"validate"))[0].statement.statements.filter(ts.isIfStatement);
  const publish=loops(method(store,"commit"));
  assert.deepEqual(publish[0].statement.statements.map(compact),["constentry={descriptor,owner}","constendpoint=typertEndpoint(descriptor)",
    "this.entries.set(endpoint,entry)","this.ids.set(descriptor.id,entry)","this.history.add(endpoint)"]);
  assert.ok(call(publish[1],"this.changes.emit"));
  const remove=loops(method(store,"withdraw"))[0].statement.statements;
  assert.deepEqual(remove.slice(2).map(compact),["if(entry?.owner!==owner)continue","this.entries.delete(endpoint)",
    "if(this.ids.get(descriptor.id)===entry)this.ids.delete(descriptor.id)","removed.push(endpoint)"]);
  assert.equal(compact(method(store,"hasSeen").body.statements[0]),"returnthis.history.has(endpoint)");
  const resolve=method(gateway,"resolveDescriptor").body.statements;
  assert.equal(compact(resolve[0]),"conststrict=this.ctx.typert.local.get(endpoint)");
  assert.equal(compact(resolve[1]),"if(strict!==undefined)returnstrict");
  assert.ok(ts.isThrowStatement(resolve[2].thenStatement.statements[0]));
  assert.equal(compact(resolve[2].expression),"this.ctx.typert.local.hasSeen(endpoint)");
  assert.equal(compact(resolve[3]),"returnthis.resolveSrcDescriptor(namespace,method,endpoint)");
  const phase=method(gateway,"prepareInvocation");
  assert.ok(call(phase,"this.resolveDescriptor").end<call(phase,"validateArguments").pos);
  assert.ok(call(phase,"validateArguments").end<call(phase,"this.resolveReceiverContext").pos);
  const code=[];
  function fn(name,params,ty,expr) {code.push("function "+name+"("+params+"): "+ty+" { return "+expr+"; }");}
  fn("drEndpointConflict","inBatch: boolean, present: boolean","boolean",
    lower(checks[0].expression,{"endpoints.has(endpoint)":"inBatch","this.entries.has(endpoint)":"present"}));
  fn("drIdConflict","inBatch: boolean, present: boolean","boolean",
    lower(checks[1].expression,{"this.ids.has(descriptor.id)":"present","ids.has(descriptor.id)":"inBatch"}));
  fn("drSelection","active: boolean, seen: boolean","string",
    lower(resolve[1].expression,{"strict !== undefined":"active"})+' ? "strict" : '+lower(resolve[2].expression,{"this.ctx.typert.local.hasSeen(endpoint)":"seen"})+' ? "withdrawn" : "src"');
  write(code.join("\n")+"\n");
};
