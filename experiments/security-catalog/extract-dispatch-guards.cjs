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
const guard = only(child,n=>ts.isCallExpression(n) && n.expression.getText()==="childCtx.tools.guard").arguments[0].body;
assert.ok(ts.isConditionalExpression(guard));
assert.equal(compact(guard.condition),"captured===undefined&&pending===undefined");
assert.equal(guard.whenTrue.getText(),"undefined");
const why = guard.whenFalse;
assert.equal(why.templateSpans.length,1);
assert.equal(why.templateSpans[0].expression.getText(),"exec.name");
const condition = guard.condition.getText().replace("captured === undefined","!captured").replace("pending === undefined","!pending");
fs.writeFileSync(path.join(out,"DispatchGuardsProgram.ts"),[
  "function dgAbstains(captured: boolean, pending: boolean): boolean { return "+condition+"; }",
  "function dgReason(name: string): string { return "+JSON.stringify(why.head.text)+" + name + "+
    JSON.stringify(why.templateSpans[0].literal.text)+"; }"
].join("\n")+"\n");
