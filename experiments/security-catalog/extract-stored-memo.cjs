// Current and historical lookups share one bounded Map in the pinned JSONL backend.
const assert=require("node:assert/strict");
module.exports=function({ts,dsh,decl,only,call,lower,write}) {
  const backend=dsh("session/session-persistence-jsonl/src/index.ts");
  const contract=dsh("session/session-persistence/src/storage-contract.ts");
  const compact=n=>n.getText().replace(/\s/gu,"");
  const expressions=[];
  function probe(method,key,revision,fn) {
    const body=decl(backend,method);
    assert.equal(compact(call(body,"this.coldLogMemo.get").arguments[0]),key);
    const branch=only(body,n=>ts.isIfStatement(n) && compact(n.expression).startsWith("memoized?.status==="));
    const stmts=branch.thenStatement.statements;
    assert.deepEqual(stmts.slice(-3).map(compact),[
      "this.coldLogMemo.delete("+key+")","this.coldLogMemo.set("+key+",memoized)","returnmemoized"]);
    if (method==="loadStoredMigration") {
      const failure=stmts[0];
      assert.equal(compact(call(failure,"memoized.validateRelatedSources")),"memoized.validateRelatedSources()");
      assert.equal(compact(failure.catchClause.block.statements[0]),"this.coldLogMemo.delete(id)");
    }
    const expression=lower(branch.expression,{"memoized?.status":"status","memoized.revision":"cached",
      ...(revision==="sourceRevision"?{sourceRevision:"probe"}:{})});
    if(fn) expressions.push("function "+fn+"(status: string, cached: string, probe: string): boolean { return "+expression+"; }");
    return expression;
  }
  const current=probe("readStoredLog","expectedId","probe","smCurrent");
  assert.equal(probe("requireStoredLog","id","probe"),current);
  probe("loadStoredMigration","id","sourceRevision","smPrepared");
  const memo=decl(backend,"memoizeStoredLog").body.statements;
  assert.deepEqual(memo.slice(0,2).map(compact),["this.coldLogMemo.delete(id)","this.coldLogMemo.set(id,stored)"]);
  assert.equal(compact(memo[2].expression),"this.coldLogMemo.keys()");
  assert.equal(compact(memo[2].statement.statements[0].expression),"this.coldLogMemo.size<=COLD_LOG_MEMO_MAX_ENTRIES");
  assert.equal(compact(memo[2].statement.statements[1]),"this.coldLogMemo.delete(oldest)");
  const cap=decl(backend,"COLD_LOG_MEMO_MAX_ENTRIES").initializer.getText();
  expressions.push("function smLimit(): number { return "+cap+"; }");
  const guard=only(decl(contract,"assertStoredId"),ts.isIfStatement).expression;
  expressions.push("function smWrong(header: string, key: string): boolean { return "+lower(guard,{"meta.id":"header", "!== id":"!== key"})+"; }");
  for(const [method,key,header] of [["decodeStoredLog","expectedId","parsed.meta"],["prepareStoredMigration","id","meta"]]){
    const body=decl(backend,method), check=call(body,"assertStoredId"), insert=call(body,"this.memoizeStoredLog");
    assert.deepEqual(check.arguments.map(compact),[key,header]);
    assert.ok(check.pos<insert.pos);
    assert.deepEqual(insert.arguments.map(compact),[key,"stored"]);
  }
  const publish=decl(backend,"publishStoredMigration"), result=decl(publish,"published").initializer;
  for(const key of ["meta","events"])assert.equal(compact(result.properties.find(p=>p.name.text===key).initializer),"stored."+key);
  const open=decl(backend,"open");
  assert.equal(compact(decl(open,"prepared").initializer),"awaitthis.requireStoredLog(id,options?.signal)");
  assert.deepEqual(call(open,"this.publishStoredMigration").arguments.map(compact),["id","prepared"]);
  const revision=call(decl(backend,"fileRevision"),"brandString").arguments[0];
  assert.deepEqual(revision.expression.expression.elements.map(compact),
    ["identity.dev","identity.ino","identity.size","identity.mtimeNs","identity.ctimeNs"]);
  assert.equal(revision.arguments[0].text,":");
  for(const name of ["persistBatch","persistHeader","truncateTornTail"])
    assert.equal(compact(decl(backend,name).body.statements[0]),"this.coldLogMemo.delete(header.id)");
  write(expressions.join("\n")+"\n");
};
