// Project the writer table of one backend. Pending headers, openHandles and
// diagnostics do not participate in either listener's writer lookup.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,call,lower,program,updates}) {
  const src = only(dsh("session/session-persistence-jsonl/src/storage.ts"),n=>ts.isClassDeclaration(n) && n.name?.text==="JsonlBackendTracker");
  const compact = n => n.getText().replace(/\s+/gu,"");
  const method = name => decl(src,name);
  assert.equal(compact(only(src,n=>ts.isPropertyDeclaration(n) && n.name.getText()==="writers").initializer),"newMap<SessionId,JsonlSessionHandle|null>()");
  const writerCalls = [];
  const walk = n => {
    if (ts.isCallExpression(n) && /^this\.writers\.(set|delete|clear)$/u.test(n.expression.getText())) writerCalls.push(n);
    ts.forEachChild(n,walk);
  };
  walk(src);
  const ops = [];
  const set = (node,key) => {
    assert.equal(node.expression.getText(),"this.writers.set");
    assert.equal(compact(node.arguments[0]),key);
    const value = compact(node.arguments[1]);
    assert.ok(["null","handle"].includes(value));
    ops.push(node);
    return value==="null" ? ".claimed" : ".writing handle";
  };
  const remove = (node,key) => {
    assert.equal(compact(node),"this.writers.delete("+key+")");
    ops.push(node);
    return ".free";
  };
  const rows = [];
  for (const [name,key,op] of [["registerCreated","header.id","create"],["claimWrite","id","claim"]]) {
    const stmts = method(name).body.statements;
    const guard = stmts[0];
    assert.ok(ts.isThrowStatement(guard.thenStatement));
    assert.equal(compact(guard.expression),"this.writers.has("+key+")");
    rows.push("  | ."+op+" => if claimed then old else "+set(stmts[1].expression,key));
  }
  const rollback=method("releaseClaim").body.statements;
  assert.equal(rollback.length,1);
  rows.push("  | .rollback => "+remove(rollback[0].expression,"id"));
  const adopt=method("adopt").body.statements[1],release=method("release").body.statements;
  assert.ok(ts.isReturnStatement(release[1].thenStatement));
  rows.push("  | .adopt access handle => if Pure.jrAdopt access then "+set(adopt.thenStatement.expression,"handle.id")+" else old");
  rows.push("  | .release access => if Pure.jrSkipRelease access then old else "+remove(release[2].expression,"handle.id"));
  assert.deepEqual(new Set(ops),new Set(writerCalls));
  const service = only(dsh("session/session-persistence-jsonl/src/index.ts"),
    n=>ts.isClassDeclaration(n) && n.name?.text==="JsonlSessionPersistence");
  const handles = [];
  ts.forEachChild(service,function visit(n) {
    if (ts.isCallExpression(n) && n.expression.getText()==="this.tracker.adopt") {
      const handle=n.arguments[0];
      assert.ok(ts.isNewExpression(handle) && handle.expression.getText()==="JsonlSessionHandle");
      handles.push([compact(handle.arguments[0]),compact(handle.arguments[1]),handle.arguments[3].text]);
    }
    ts.forEachChild(n,visit);
  });
  assert.deepEqual(handles,[["this","snapshot.id","write"],["this","id","read"],["this","id","read"],["this","id","write"]]);
  assert.equal(compact(decl(service,"releaseHandle").body.statements[0]),"this.tracker.release(handle,materialized)");
  const install=method("install"), hooks=new Map();
  ts.forEachChild(install,function visit(n){
    if (ts.isCallExpression(n) && n.expression.getText()==="ctx.on") hooks.set(n.arguments[0].text,n.arguments[1]);
    ts.forEachChild(n,visit);
  });
  const event=hooks.get("session/event"), flush=hooks.get("session/flush");
  assert.deepEqual(event.body.statements.map(s=>s.expression.expression.getText()),["writers.get(session.id)?.enqueueLive"]);
  assert.equal(call(event,"writers.get(session.id)?.enqueueLive").arguments[0].getText(),"event");
  const [capture,skip,invoke]=flush.body.statements;
  assert.equal(flush.body.statements.length,3);
  assert.equal(compact(capture),"constwriter=writers.get(session.id)");
  assert.equal(compact(skip.thenStatement),"returnundefined");
  assert.deepEqual(invoke.expression.expression.expression.body.statements.map(compact),["awaitwriter.drainLive()","awaitwriter.flush()"]);
  const params=(name,sig,body)=>"function "+name+"("+sig+"):boolean { return "+body+"; }\n";
  program(params("jrAdopt","access:string",lower(adopt.expression,{"handle.access":"access"}))+
    params("jrSkipRelease","access:string",lower(release[1].expression,{"handle.access":"access"}))+
    params("jrSkipFlush","reserved:boolean, missing:boolean",lower(skip.expression,{"writer === null":"reserved","writer === undefined":"missing"})));
  updates(["import «JournalRouteProgram.types»","namespace HarnessSecurity.JournalRoute",
    "inductive Slot | free | claimed | writing (handle : Nat) deriving DecidableEq, Repr",
    "inductive Op | create | claim | rollback | adopt (access : String) (handle : Nat) | release (access : String) deriving Repr",
    "def changeSlot (old : Slot) (op : Op) : Slot :=",
    "  let claimed := old != .free","  match op with",...rows,"end HarnessSecurity.JournalRoute",""].join("\n"));
};
