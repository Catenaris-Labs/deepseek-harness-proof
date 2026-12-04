const assert = require("node:assert/strict");
module.exports = function({ts,dsh,decl,only,call,write}){
  const files=dsh("api/workspace-files/src/index.ts"), changes=dsh("api/workspace-files/src/changes.ts");
  dsh("util/deque/src/index.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  assert.deepEqual(call(decl(files,"changes"),"this.feed.follow").arguments.map(compact),
    ["workspaceFileScope.workspaceRoot","path","signal"]);
  const follow=decl(changes,"follow");
  const stat=decl(follow,"stat").initializer;
  assert.deepEqual(call(stat,"this.ctx.fs.stat").arguments.map(compact),["target","signal"]);
  const outside=only(stat,n=>ts.isIfStatement(n)&&n.expression.getText().includes("this.ctx.fs.contains"));
  const loop=only(follow,n=>ts.isForOfStatement(n)&&n.awaitModifier);
  assert.equal(compact(loop.initializer),"const[observed]");
  const [skip,read,stop,path,out]=loop.statement.statements;
  assert.deepEqual([skip.thenStatement,read,stop,path].map(compact),[
    "continue","constinfo=awaitstat()","if(aborted())return","constabsolutePath=this.ctx.fs.processPath(target)"]);
  const keys=skip.expression.getText().replace("observed.targetKey","seen").replace("target.targetKey","watched");
  assert.ok(compact(out).includes("info!==undefined?{absolutePath,version:info.version}:{absolutePath,absent:true}"));
  const test=outside.expression.getText().replace("info?.type","kind").replace("this.ctx.fs.contains(root, target)","inside");
  write("function watchSkip(seen: string,watched: string): boolean {return "+keys+";}\n"+
    "function watchForbidden(kind: string,inside: boolean): boolean {return "+test+";}");
};
