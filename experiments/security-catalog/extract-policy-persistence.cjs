const assert = require("node:assert/strict");

module.exports = function extract({dsh, decl, ts, only, lower, write}) {
  const service = dsh("session/session-projection-cache/src/index.ts");
  const registry = dsh("session/session-projection/src/index.ts");
  const compact = node => node.getText().replace(/\s+/gu, "");
  const statements = name => decl(service, name).body.statements;
  const ret = name => only(decl(service, name), ts.isReturnStatement).expression;
  const writeBody = statements("write");
  assert.deepEqual(writeBody.map(compact), [
    "constrows=this.ctx.sessionProjections.checkpoint(session)", "this.markClean(session)",
    "if(this.ctx.sessions.get(session.id)===session)awaitthis.ctx.sessions.flush(session)",
    "awaitthis.put(session.id,identityOf(session.header,session.inheritedEventCount),rows,)",
  ]);
  const put = statements("put");
  assert.equal(compact(put[0]), "constdetached=snapshotJsonValue(rows)");
  assert.equal(compact(put[1].expression), "detached===undefined");
  assert.ok(ts.isThrowStatement(put[1].thenStatement.statements[0]));
  assert.equal(compact(put[2]), "awaitthis.requireTable().put(id,{identity,rows:detachedasCheckpointRecord['rows']})");
  const identifier = statements("identityOf");
  assert.equal(compact(identifier[0]),"constcut=SessionLogOffset(inheritedEventCount)");
  assert.equal(compact(identifier[1].expression),"!header.isSeeded&&cut!==0");
  assert.ok(ts.isThrowStatement(identifier[1].thenStatement.statements[0]));
  assert.equal(compact(identifier[2]),"return{...lifecycleIdentityOf(header),inheritedEventCount:cut}");
  assert.equal(compact(ret("lifecycleIdentityOf")),"{formatVersion:header.version,createdAt:header.createdAt,...header.cwd===undefined?{}:{cwd:header.cwd},isSeeded:header.isSeeded,}");
  const record = statements("recordFor");
  assert.deepEqual(record.map(compact),["constrecord=this.requireTable().get(id)",
    "if(record===undefined)returnundefined","returnidentityMatches(record.identity,expected)?record:undefined"]);
  const prepared = statements("hydratePrepared");
  assert.equal(compact(prepared[0]),"constrecord=this.recordFor(session.id,identityOf(session.header,session.inheritedEventCount),)");
  const empty = "returnthis.ctx.sessionProjections.hydrate(session,{},events,SessionLogOffset(0))";
  assert.equal(compact(prepared[1].thenStatement.statements[0]),empty);
  assert.equal(compact(prepared[2].catchClause.block.statements[0]),empty);
  assert.equal(compact(prepared[2].tryBlock.statements[0]),
    "returnthis.ctx.sessionProjections.hydrate(session,record.rows,events,SessionLogOffset(0),)");
  const cold = statements("coldSnapshot");
  assert.equal(compact(cold[0]),"constidentity=identityOf(meta,inheritedEventCount)");
  assert.equal(compact(cold[1]),"constrestored=this.ctx.sessionProjections.restore(this.recordFor(meta.id,identity)?.rows??{},events,SessionLogOffset(0),meta,inheritedEventCount,)");
  const scheduled = only(cold[2], n=>ts.isCallExpression(n)&&n.expression.getText()==="this.put");
  assert.equal(compact(scheduled),"this.put(meta.id,identity,restored.checkpoint)");
  assert.equal(compact(cold[3]),"returnrestored.snapshot");
  const checkpoint = decl(registry,"checkpoint");
  const cell = decl(checkpoint,"cell").initializer;
  assert.equal(compact(cell),"registration.refs===0?registration.cells.get(session):this.cellFor(registration,session)");
  const row = only(checkpoint,n=>ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.EqualsToken).right;
  assert.equal(compact(row),"{ver:registration.def.stateVersion,seq:cell.observedSeq,val:structuredClone(cell.state),}");
  const hydrated = decl(registry,"hydrate");
  const keep = only(hydrated,n=>ts.isIfStatement(n)&&compact(n.expression).includes("current.observedSeq>row.seq"));
  assert.ok(ts.isContinueStatement(keep.thenStatement));
  const outputs=[];
  function emit(name, params, node, replacements) {
    outputs.push("function "+name+"("+params+"): boolean { return "+lower(node,replacements)+"; }");
  }
  emit("ppAttached","same: boolean",writeBody[2].expression,{"this.ctx.sessions.get(session.id) === session":"same"});
  emit("ppLifecycle","created: boolean, directory: boolean, seeded: boolean",ret("lifecycleIdentityMatches"),{
    "stored.createdAt === expected.createdAt":"created","stored.cwd === expected.cwd":"directory",
    "(stored.isSeeded ?? false) === expected.isSeeded":"seeded"});
  emit("ppFormat","format: boolean, life: boolean",ret("currentLifecycleMatches"),{
    "stored.formatVersion === expected.formatVersion":"format","lifecycleIdentityMatches(stored, expected)":"life"});
  emit("ppIdentity","life: boolean, cut: boolean",ret("identityMatches"),{
    "currentLifecycleMatches(stored, expected)":"life","(stored.inheritedEventCount ?? 0) === expected.inheritedEventCount":"cut"});
  emit("ppKeep","present: boolean, observed: number, restored: number",keep.expression,{
    "current !== undefined":"present","current.observedSeq":"observed","row.seq":"restored"});
  write(outputs.join("\n")+"\n");
};
