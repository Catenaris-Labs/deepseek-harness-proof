// Lower the stock structured-child guard and its denial message. The registry
// iterates JS callbacks, so the Lean consumer folds their synchronous results.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,parse,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
function pinned(p) {
  const data = fs.readFileSync(path.join(dsh,p));
  assert.equal(createHash("sha256").update(data).digest("hex"),require("./sources.json")["dsh:"+p]);
  return parse(data.toString());
}
const child = pinned("packages/subagent/subagent/src/structured.ts");
const tools = pinned("packages/core/tools/src/index.ts");
const store = pinned("packages/core/scope/src/store.ts");
const compact = n => n.getText().replace(/\s+/gu,"");
const check = decl(tools,"checkGuards");
const [layers,miss] = check.body.statements;
assert.equal(compact(layers.expression),"[this.guards.global,...this.guards.chainLayers(exec.agent)]");
const loop = layers.statement.statements[0];
assert.equal(compact(loop.expression),"layer.guards.values()");
const [call,test] = loop.statement.statements;
assert.equal(compact(call),"constdenial=guard(exec)");
assert.equal(compact(test),"if(denial!==undefined)returntypeofdenial==='string'?{reason:denial}:denial");
assert.equal(compact(miss),"returnundefined");
assert.equal(compact(decl(store,"chainLayers").body.statements[1].expression),"scopeChainOf(scope).reverse()");
// The live iterator is bound to one Map. Each append gets an independent
// Symbol. Removing the last active entry replaces that Map.
const anonymous = only(store, n => ts.isClassDeclaration(n) && n.name?.text === "AnonymousEntries");
assert.equal(compact(anonymous.members[0].initializer), "newMap<symbol,V>()");
assert.equal(compact(decl(anonymous, "values").body), "{returnthis.data.values()}");
const append = decl(anonymous, "append").body.statements;
assert.deepEqual(append.slice(0, -1).map(compact), [
  "constdata=this.data", "constkey=Symbol()", "data.set(key,value)", "letactive=true",
]);
const undo = append.at(-1).expression.body.statements;
assert.deepEqual(undo.slice(0, -1).map(compact), ["if(!active)return", "active=false", "data.delete(key)"]);
const rotate = undo.at(-1);
assert.equal(compact(rotate.thenStatement), "this.data=newMap()");
assert.equal(compact(rotate.expression), "data.size===0&&this.data===data");
const replaceTable = rotate.expression.getText().replace("data.size", "remaining").replace("this.data === data", "sameTable");
const guardLayer = only(tools, n => ts.isClassDeclaration(n) && n.name?.text === "GuardLayer");
assert.equal(compact(guardLayer.members[0].initializer), "newAnonymousEntries<ToolGuard>()");
assert.equal(compact(decl(guardLayer,"isEmpty").body), "{returnthis.guards.isEmpty()}");
assert.equal(compact(decl(anonymous,"isEmpty").body), "{returnthis.data.size===0}");
assert.equal(compact(only(tools, n => ts.isMethodDeclaration(n) && n.name?.text === "guard").body), "{returnthis.guards.effect(this.ctx,layer=>layer.guards.append(guard),{label:'tools.guard()'})}");
const effect = decl(store,"effect");
assert.equal(compact(decl(effect,"scope").initializer), "scopeOf(ctx)");
const chooseLayer = only(effect,n => ts.isIfStatement(n) && compact(n.expression) === "scope===undefined");
assert.equal(compact(chooseLayer.thenStatement), "{layer=this.global}");
assert.deepEqual(chooseLayer.elseStatement.statements.map(compact), [
  "constexisting=this.scoped.get(scope)",
  "if(existing===undefined){layer=this.createLayer(scope)this.scoped.set(scope,layer)created=true}else{layer=existing}",
]);
const guardStore = only(tools, n => ts.isPropertyDeclaration(n) && n.name?.text === "guards" && n.initializer && ts.isNewExpression(n.initializer) && n.initializer.expression.getText() === "ScopedLayers");
assert.equal(compact(guardStore.initializer), "newScopedLayers(()=>newGuardLayer(),()=>{})");
const yielded = only(effect, ts.isYieldExpression).expression.body.statements;
assert.equal(compact(yielded[0]), "undo()");
assert.equal(compact(yielded[1].thenStatement), "this.scoped.delete(scope)");
assert.equal(compact(yielded[1].expression), "scope!==undefined&&layer.isEmpty()");
const reclaim = yielded[1].expression.getText().replace("scope !== undefined", "hasScope").replace("layer.isEmpty()", "empty");
const guard = only(child,n=>ts.isCallExpression(n) && n.expression.getText()==="childCtx.tools.guard").arguments[0].body;
assert.ok(ts.isConditionalExpression(guard));
assert.equal(compact(guard.condition),"captured===undefined&&pending===undefined");
assert.equal(guard.whenTrue.getText(),"undefined");
const why = guard.whenFalse;
assert.equal(why.templateSpans.length,1);
assert.equal(why.templateSpans[0].expression.getText(),"exec.name");
const condition = guard.condition.getText().replace("captured === undefined","!captured").replace("pending === undefined","!pending");
fs.writeFileSync(path.join(out,"DispatchGuardsProgram.ts"),[
  "function dgReclaimLayer(hasScope: boolean, empty: boolean): boolean { return "+reclaim+"; }",
  "function dgReplaceTable(remaining: number, sameTable: boolean): boolean { return "+replaceTable+"; }",
  "function dgAbstains(captured: boolean, pending: boolean): boolean { return "+condition+"; }",
  "function dgReason(name: string): string { return "+JSON.stringify(why.head.text)+" + name + "+
    JSON.stringify(why.templateSpans[0].literal.text)+"; }"
].join("\n")+"\n");
