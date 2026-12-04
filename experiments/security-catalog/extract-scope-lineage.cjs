const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,lower,write}) {
  const src=dsh("core/scope/src/index.ts");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const link=decl(src,"linkScopeParent").body.statements;
  const bind=decl(src,"bindScopeParent").body.statements;
  const chain=decl(src,"scopeChainOf").body.statements;
  assert.deepEqual(link.map(s=>ts.SyntaxKind[s.kind]),["ForStatement","ExpressionStatement"]);
  assert.equal(compact(link[0].initializer),"letcursor:ScopeKey|undefined=parent");
  assert.equal(compact(link[0].condition),"cursor!==undefined");
  assert.equal(compact(link[0].incrementor),"cursor=scopeParents.get(cursor)");
  const cycle=only(link[0],ts.isIfStatement);
  assert.ok(ts.isThrowStatement(cycle.thenStatement));
  assert.equal(compact(link[1]),"scopeParents.set(key,parent)");
  assert.deepEqual(bind.map(s=>ts.SyntaxKind[s.kind]),["IfStatement","ExpressionStatement","ReturnStatement"]);
  assert.ok(ts.isThrowStatement(bind[0].thenStatement.statements[0]));
  assert.equal(compact(bind[1]),"linkScopeParent(key,parent)");
  assert.equal(compact(bind[2].expression.properties[0].body),"{linkScopeParent(key,next)}");
  assert.equal(compact(chain[0]),"constchain:ScopeKey[]=[]");
  assert.equal(compact(chain[1]),"for(letcursor=key;cursor!==undefined;cursor=scopeParents.get(cursor))chain.push(cursor)");
  assert.equal(compact(chain[2]),"returnchain");
  write("function slCycle(same: boolean): boolean { return "+lower(cycle.expression,{"cursor === key":"same"})+"; }\n"+
    "function slExisting(present: boolean): boolean { return "+lower(bind[0].expression,{"scopeParents.has(key)":"present"})+"; }\n");
};
