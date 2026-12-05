// Project Session.fromRestore's inherited-prefix checks after envelope validation.
// The two array operations are interpreted as lookup and suffix membership in Lean.
const assert=require("node:assert/strict");
module.exports=function({dsh,ts,only,decl}){
  const session=dsh("core/session/src/index.ts");
  const cls=only(session,n=>ts.isClassDeclaration(n)&&n.name?.text==="Session");
  const ctor=only(cls,ts.isConstructorDeclaration);
  const compact=n=>n.getText().replace(/\s/gu,"");
  const guards=ctor.body.statements.filter(ts.isIfStatement);
  function rejection(message){
    const g=guards.find(g=>g.thenStatement.getText().includes("'"+message+"'"));
    assert.ok(g && g.thenStatement.statements.length===1 && ts.isThrowStatement(g.thenStatement.statements[0]));
    return g.expression;
  }
  const zero=rejection("unseeded session inherited event count must be 0");
  const bound=rejection("session inherited event count exceeds its event log");
  const later=rejection("session inherited event count must identify the final inherited marker");
  assert.equal(compact(decl(ctor,"seedMarker").initializer),"this.log[inheritedEventCount]");
  const marked=decl(ctor,"markedSeed").initializer;
  assert.equal(compact(marked),"seedMarker?.type==='session/end-seed'&&seedMarker.data.inherited===true");
  assert.equal(compact(later),"markedSeed&&this.log.slice(inheritedEventCount+1).some(event=>event.type==='session/end-seed'&&event.data.inherited===true)");
  return "function cutRejectUnseeded(seeded: boolean, inheritedEventCount: number): boolean { return "+
    zero.getText().replace("this.header.isSeeded","seeded")+"; }\n"+
    "function cutRejectLength(inheritedEventCount: number, length: number): boolean { return "+
    bound.getText().replace("this.log.length","length")+"; }\n"+
    "function cutMarked(tag: string, inherited: boolean): boolean { return "+
    marked.getText().replace("seedMarker?.type","tag").replace("seedMarker.data.inherited","inherited")+"; }\n"+
    "function cutRejectLater(markedSeed: boolean, later: boolean): boolean { return "+
    later.getText().replace(later.right.getText(),"later")+"; }\n";
};
