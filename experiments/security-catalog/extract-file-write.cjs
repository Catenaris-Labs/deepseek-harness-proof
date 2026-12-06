// Extract branch predicates and check the transfers of the checked path.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,call,write}) {
  const tool = dsh("fs/tool-fs/src/write.ts");
  const fence = decl(dsh("fs/fs-sandbox/src/index.ts"),"checkedTarget");
  const local = dsh("fs/fs-local/src/index.ts");
  const atomic = decl(dsh("fs/fs-local/src/fsio.ts"),"writeFileAtomic");
  const roots = dsh("sandbox/sandbox/src/roots.ts");
  const compact = n => n.getText().replace(/\s+/g,"");
  function args(node, name, expected) {
    assert.deepEqual(call(node,name).arguments.map(compact),expected);
  }
  args(decl(dsh("fs/tool-fs/src/session-cwd.ts"),"sessionResolveOptions"),"ctx.workingDirectory.ensure",["exec.agent","exec.signal"]);
  args(tool,"ctx.fs.resolve",["input.filePath","awaitsessionResolveOptions(ctx,exec)"]);
  args(tool,"sandbox.resolvePolicy",["'write'","args","exec"]);
  args(tool,"ctx.fs.writeText",["target","input.content","intent","exec.signal","sandboxPolicy"]);
  args(fence,"this.resolve",["target.displayPath"]);
  args(fence,"isPathUnder",["fresh.targetKey","root"]);
  args(fence,"writableRoots",["policy"]);
  const provider = dsh("fs/fs-sandbox/src/index.ts");
  args(decl(provider,"writeText"),"super.writeText",["awaitthis.checkedTarget(target,sandboxPolicy)","content","expected","signal"]);
  const method = decl(local,"writeText");
  assert.equal(compact(call(method,"this.withLock").arguments[0]),"target.targetKey");
  args(method,"this.writeTarget",["target","expected"]);
  args(method,"writeFileAtomic",["target.targetKey","content","existing?.mode","signal","this.internals",
    "{displayPath:target.displayPath,createIfAbsent:expected?.kind==='createIfAbsent'}"]);
  args(atomic,"linkFile",["tempPath","absolutePath"]);
  args(atomic,"replaceFile",["absolutePath","tempPath"]);
  function walk(n, pred, hits=[]) {
    if (pred(n)) hits.push(n);
    ts.forEachChild(n,child=>{walk(child,pred,hits)});
    return hits;
  }
  const renames=walk(atomic,n=>ts.isCallExpression(n)&&n.expression.getText()==="rename");
  assert.equal(renames.length,2);
  for(const n of renames) assert.deepEqual(n.arguments.map(compact),["tempPath","absolutePath"]);
  // The two renames occupy different arms. Only a rejected Windows replace
  // with ENOENT proceeds to the fallback; successful replacement skips it.
  const create = only(atomic,n=>ts.isIfStatement(n)&&compact(n.expression)==="options.createIfAbsent");
  const windows = create.elseStatement;
  assert.ok(ts.isIfStatement(windows));
  assert.deepEqual(windows.thenStatement.statements.map(n=>n.kind),[ts.SyntaxKind.TryStatement]);
  const attempt = windows.thenStatement.statements[0];
  const statements = block => block.statements.map(compact);
  assert.deepEqual(statements(attempt.tryBlock),["awaitreplaceFile(absolutePath,tempPath)"]);
  assert.deepEqual(statements(attempt.catchClause.block),["if(!isENOENT(error))throwerror","awaitrename(tempPath,absolutePath)"]);
  assert.equal(attempt.finallyBlock,undefined);
  assert.deepEqual(statements(windows.elseStatement),["awaitrename(tempPath,absolutePath)"]);
  const containment = dsh("fs/fs-sandbox/src/containment.ts");
  const under = decl(containment,"isPathUnder");
  args(under,"isLexicallyUnder",["path","root","caseSensitive"]);
  args(under,"sameIdentity",["ancestorInfo","rootInfo"]);
  args(under,"dirname",["ancestor"]);
  assert.equal(compact(decl(containment,"sameIdentity").body.statements[0].expression),
    "left.dev===right.dev&&left.ino===right.ino");
  assert.equal(compact(decl(containment,"isLexicallyUnder").body.statements.at(-1)),
    "returncomparableTarget.startsWith(prefix)");
  const modeTests=fence.body.statements.filter(ts.isIfStatement).slice(0,2);
  assert.equal(compact(modeTests[0].thenStatement),"returntarget");
  const workspace=decl(roots,"workspaceWritableRoots");
  const checkWorkspace=workspace.body.statements[0].expression.getText().replace("policy.mode","mode");
  const win=only(atomic,n=>ts.isIfStatement(n)&&compact(n.expression)==="platform==='win32'&&existingDestination"&&n.elseStatement).expression.getText();
  write([
    ...modeTests.map((n,i)=>'function '+['fwUnconfined','fwReadOnly'][i]+'(mode: string): boolean { return '+n.expression.getText()+'; }'),
    'function fwNoRoots(mode: string): boolean { return '+checkWorkspace+'; }',
    'function fwReplace(platform: string, existingDestination: boolean): boolean { return '+win+'; }'
  ].join('\n'));
};
