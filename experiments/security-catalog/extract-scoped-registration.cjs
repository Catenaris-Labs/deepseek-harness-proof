const assert = require("node:assert/strict");

module.exports = function extract({ts, source, dsh, decl, only, call, lower, write}) {
  const tool = dsh("core/tools/src/index.ts");
  const store = dsh("core/scope/src/store.ts");
  const utility = source("dsh:vendor/cordis/src/utils.ts");
  const service = source("dsh:vendor/cordis/src/service.ts");
  const context = source("dsh:vendor/cordis/src/context.ts");
  const fiber = source("dsh:vendor/cordis/src/fiber.ts");
  const compact = node => node.getText().replace(/\s+/gu,"");
  const method = (tree, name) => only(tree,n => ts.isMethodDeclaration(n) && n.name.getText() === name && n.body);
  assert.ok(compact(only(service,ts.isConstructorDeclaration)).includes("property:'ctx'"));
  assert.ok(compact(method(context,"extend")).includes("Object.create(getTraceable(this,this))"));
  assert.ok(compact(decl(utility,"createShadow")).includes("useSite.extend({[symbols.shadow]:defSite})"));
  assert.ok(compact(decl(utility,"createShadowMethod")).includes("if(thisArg===outer)thisArg=shadow"));
  assert.ok(compact(decl(dsh("core/scope/src/index.ts"),"createScope")).includes("fiber.ctx.extend({[kScope]:key})"));
  const register = method(tool,"register");
  const guards = register.body.statements.filter(ts.isIfStatement);
  assert.equal(guards.length,3);
  for (const g of guards) assert.ok(ts.isThrowStatement(g.thenStatement.statements[0]));
  assert.equal(compact(decl(register,"name").initializer),"definition.name");
  assert.equal(compact(call(register,"assertSupportedJsonSchema").arguments[0]),"output.schema");
  assert.deepEqual(call(register,"this.layers.effect").arguments.map(compact),
    ["this.ctx","layer=>layer.tools.insert(name,{definition,when:options.when})","{label:'tools.register()'}"]);
  const layer = method(store,"effect");
  assert.equal(compact(decl(layer,"scope").initializer),"scopeOf(ctx)");
  assert.ok(compact(layer).includes("undo=action(layer)"));
  assert.ok(compact(layer).includes("yield()=>{undo()"));
  assert.equal(compact(decl(dsh("core/scope/src/index.ts"),"scopeOf").body.statements[0]),"return(ctxasContext&{[kScope]?:ScopeKey})[kScope]");
  const named = only(store,n => ts.isClassDeclaration(n) && n.name.text === "NamedEntries");
  const insert = compact(method(named,"insert"));
  assert.ok(insert.includes("if(data.has(name))throwthis.duplicateError(name)data.set(name,value)"));
  assert.ok(insert.includes("letactive=truereturn()=>{if(!active)returnactive=falsedata.delete(name)"));
  const effectNode = method(fiber,"effect");
  assert.equal(compact(effectNode.body.statements[0]),"this.assertActive()");
  assert.equal(compact(effectNode.body.statements[1].expression),"this.state===FiberState.UNLOADING");
  assert.equal(compact(method(fiber,"assertActive").body.statements[0]),"if(this.uid!==null)return");
  const effect = compact(effectNode);
  assert.ok(effect.includes("if(!runner.epoch)returnsetupFailed?inFlight:undefinedrunner.epoch=false"));
  assert.ok(effect.includes("if(disposing)returndisposalTaskdisposing=true"));
  const reserved = decl(dsh("core/tools/src/contracts.ts"),"RUN_CODE_NAME").initializer;
  const lines = [];
  function emit(name, args, expression, map) {
    lines.push("function " + name + "(" + args + "): boolean { return " + lower(expression,map) + "; }");
  }
  emit("srBadOutput","absent: boolean, object: boolean, render: boolean, hasMeta: boolean, metaCallable: boolean",guards[0].expression,
    {"output === undefined":"absent","typeof output !== 'object'":"!object","typeof output.render !== 'function'":"!render","output.presentationMeta !== undefined":"hasMeta","typeof output.presentationMeta !== 'function'":"!metaCallable"});
  emit("srBadTimeout","present: boolean, finite: boolean, positive: boolean",guards[1].expression,
    {"timeoutMs !== undefined":"present","Number.isFinite(timeoutMs)":"finite","timeoutMs <= 0":"!positive"});
  emit("srReserved","name: string",guards[2].expression,{"RUN_CODE_NAME":reserved.getText()});
  write(lines.join("\n")+"\n");
};
