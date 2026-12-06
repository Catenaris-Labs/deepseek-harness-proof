// Project the guards at the POSIX local writer's publication boundary.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file}=require("./source-fixture.cjs")(compiler,dsh);
const io=file("fs/fs-local/src/fsio.ts"),atomic=decl(io,"writeFileAtomic");
const end=only(atomic,n=>ts.isIfStatement(n)&&n.expression.getText()==="options.createIfAbsent");
const guard=only(decl(io,"throwIfAborted"),ts.isIfStatement);
assert.equal(guard.expression.getText(),"signal?.aborted");
const calls=[];
function visit(n){
  if(ts.isCallExpression(n))calls.push(n.expression.getText());
  ts.forEachChild(n,visit);
}
visit(atomic);
assert.equal(calls.filter(x=>x==="throwIfAborted").length,3);
const positions=["throwIfAborted","mkdir","throwIfAborted","mkdir","chmod","open","handle.chmod","handle.writeFile","handle.sync",
  "internals.inspectTemp","handle.close","throwIfAborted","linkFile","replaceFile","rename","rename","removeStagingDir"];
let current=0;
for(const s of positions){const i=calls.indexOf(s,current);assert.notEqual(i,-1,s);current=i+1;}
assert.equal(end.thenStatement.statements[0].tryBlock.statements[0].getText(),"await linkFile(tempPath, absolutePath)");
assert.equal(end.elseStatement.elseStatement.statements[0].getText(),"await rename(tempPath, absolutePath)");
const local=file("fs/fs-local/src/index.ts");
const write=decl(local,"writeText").getText();
assert.ok(write.includes("await writeFileAtomic(target.targetKey, content, existing?.mode, signal, this.internals,"));
assert.ok(write.includes("createIfAbsent: expected?.kind === 'createIfAbsent'"));
const pipeline=decl(file("core/tools/src/pipeline.ts"),"dispatchToolBody").getText();
assert.ok(pipeline.indexOf("exec.signal = signal")<pipeline.indexOf("await tool.execute(exec.arguments, exec)"));
assert.ok(pipeline.includes("return isAborted(signal)"));
const registry=file("core/tools/src/pipeline.ts"),mint=decl(registry,"createExecution");
assert.match(mint.getText(),/callerSignal:\s*signal,/);
const batch=decl(file("core/tools/src/batch.ts"),"executeToolBatch");
assert.ok(batch.getText().includes("calls: toolCalls, signal, agent, toolSet"));
assert.ok(decl(batch,"planned").initializer.getText().includes("signal,"));
const step=only(file("core/agent-loop/src/agent.ts"),n=>ts.isMethodDeclaration(n)&&n.name.getText()==="step");
const execute=only(step,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.loopCtx.tools.execute");
assert.ok(execute.arguments[0].getText().includes("calls: toolCalls, signal, agent: this"));
// Extract the awaited POSIX operations of the staging block, including both
// optional operations. The two chmod calls on the handle have different roles.
const stageBlock=only(atomic,n=>ts.isTryStatement(n)&&n.tryBlock.statements[0]?.getText().includes("await mkdir(stagingDir"));
function stagePlan(hasMode,inspector) {
  const ops=[];
  for(const statement of stageBlock.tryBlock.statements) {
    const expr=statement.getText();
    if(expr==="handle = undefined")break;
    if(expr==="stagingCreated = true"||expr.startsWith("if (platform === 'win32'"))continue;
    if(expr.startsWith("if (mode !== undefined)")&&!hasMode)continue;
    if(expr.includes("inspectTemp")&&!inspector)continue;
    const call=only(statement,ts.isCallExpression);
    const args=call.arguments.map(x=>x.getText()).join(",");
    if(call.expression.getText()==="handle.chmod")ops.push("handle.chmod("+args+")");
    else ops.push(call.expression.getText());
  }
  assert.deepEqual(ops.slice(0,6),["mkdir","chmod","open","handle.chmod(0o600)","handle.writeFile","handle.sync"]);
  assert.equal(ops.at(-1),"handle.close");
  return JSON.stringify(ops);
}
fs.writeFileSync(path.join(out,"WriteCancelProgram.ts"),[
  'function writeStagingOps(hasMode: boolean, inspector: boolean): string[] { if (hasMode) { if (inspector) return '+
    stagePlan(true,true)+'; return '+stagePlan(true,false)+'; } if (inspector) return '+stagePlan(false,true)+'; return '+stagePlan(false,false)+'; }',
  'function localWriteStopped(aborted: boolean): boolean { return '+guard.expression.getText().replace("signal?.aborted","aborted")+'; }',
  'function localWriteOp(createIfAbsent: boolean): string { return '+end.expression.getText().replace("options.","")+' ? "link" : "rename"; }'
].join("\n")+"\n");
