// Lower the synchronous successful-append path. Hooks and actual Promise jobs
// stay explicit boundary operations; their implementations are not translated.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, root);
function member(loc, cls, name, hash) {
  const c = only(file(loc), (n) => ts.isClassDeclaration(n) && n.name?.text === cls);
  return pinned(
    only(
      c,
      (n) => ((ts.isMethodDeclaration(n) && n.body) || ts.isPropertyDeclaration(n)) && n.name?.text === name,
    ),
    hash,
  );
}
const store = "core/scope/src/store.ts",
  cordis = "../vendor/cordis/src/fiber.ts",
  events = "../vendor/cordis/src/events.ts";
const layer = member(
  store,
  "ScopedLayers",
  "effect",
  "690db5af9e617bfa0109db57dbb72930413316e268ef204a06beae0155cd4851",
);
const append = member(
  store,
  "AnonymousEntries",
  "append",
  "3f86b44d41255085600fd491d99ddc9b1f5000c0e22d161292933f58a192807b",
);
const effect = member(
  cordis,
  "Fiber",
  "effect",
  "c159e1507da61ad89762cf00135d1af83e755f1fa6b537a1f03fae779f3be240",
);
const unload = member(
  cordis,
  "Fiber",
  "_unload",
  "712d2fab78973962926bb7c4c32e002feea315325c657faeb7720a3d941d8ac1",
);
const emit = member(
  events,
  "EventsService",
  "emit",
  "b8542ec30c9204c5b1f80d2591d2a1c0ca7dd315c5b25b92cd4529d19c9aa07f",
);
member(events, "EventsService", "_resolve", "dd4f055dcded9ec8f4caf88e950532b3c17869bc45dc589b0e4544ffb2be7b47");
const notify = member(
  "core/tools/src/index.ts",
  "ToolsService",
  "layers",
  "d21e8514900a705e38aafb887d939cfdac6bd557314c9f95631df847cc7c6803",
);
const compact = (n) => n.getText().replace(/\s+/g, "");
assert.ok(compact(notify).includes("this.ctx.emit('tools/change')"));
assert.equal(
  compact(emit.body.statements[1]),
  "for(constcallbackofcallbacks)Reflect.apply(callback,thisArg,args)",
);
const one = (node, raw) => only(node, (n) => ts.isExpressionStatement(n) && compact(n.expression) === raw);
const captures = only(
  unload,
  (n) => ts.isCallExpression(n) && n.expression.getText() === "this._disposables.clear",
);
const defer = only(unload, (n) => ts.isAwaitExpression(n) && compact(n.expression) === "Promise.resolve()");
const deferredCall = only(unload, (n) => ts.isCallExpression(n) && n.expression.getText() === "runDisposable");
assert.ok(captures.pos < defer.pos && defer.pos < deferredCall.pos);
const generator = only(layer, (n) => ts.isFunctionExpression(n) && n.asteriskToken);
const yields = only(generator, (n) => ts.isYieldExpression(n));
const init = one(generator, "undo=action(layer)"),
  arm = yields,
  announce = generator.body.statements.at(-1);
assert.equal(compact(announce), "if(notify)this.onChange()");
const cleanup = yields.expression.body.statements;
assert.deepEqual(cleanup.map(compact), [
  "undo()",
  "if(scope!==undefined&&layer.isEmpty())this.scoped.delete(scope)",
  "if(notify)this.onChange()",
]);
const launch = only(
  effect,
  (n) => ts.isTryStatement(n) && n.tryBlock.statements.some((x) => compact(x) === "task=this._execute(runner)"),
);
const rollback = only(launch.catchClause, (n) => ts.isTryStatement(n));
assert.equal(compact(rollback.tryBlock.statements[0]), "cleanup=finalizeDisposal(dispose)");
assert.equal(compact(rollback.finallyBlock.statements[0]), "rejectSetup?.(reason)");
assert.equal(compact(launch.catchClause.block.statements.at(-1)), "throwreason");
const finalize = only(
  effect,
  (n) => ts.isVariableDeclaration(n) && n.name.getText() === "finalizeDisposal",
).initializer;
const invoke = only(finalize, (n) => ts.isTryStatement(n));
assert.deepEqual(invoke.catchClause.block.statements.map(compact), ["removeWrapper()", "throwerror"]);
const remove = one(finalize.body.statements.at(-2), "removeWrapper()");
assert.ok(invoke.pos < remove.pos);
const ordered = (items) =>
  items
    .sort((a, b) => a[0].pos - b[0].pos)
    .map((x) => "." + x[1])
    .join(",");
const push = one(effect, "removeWrapper=this._disposables.push(wrapper)");
assert.ok(push.pos < launch.pos);
// The normalized order data is interpreted in SetupRollback.lean.
fs.writeFileSync(
  path.join(out, "RollbackOrder.lean"),
  [
    "namespace HarnessSecurity.RollbackOrder",
    "inductive Op | append | arm | notify | undo | prune deriving DecidableEq, Repr",
    "def install : List Op := [" +
      ordered([
        [init, "append"],
        [arm, "arm"],
        [announce, "notify"],
      ]) +
      "]",
    "def rollback : List Op := [" + ordered(cleanup.map((n, i) => [n, ["undo", "prune", "notify"][i]])) + "]",
    "end HarnessSecurity.RollbackOrder",
    "",
  ].join("\n"),
);
const restrict = member(
  "core/tools/src/index.ts",
  "ToolsService",
  "restrict",
  "75e581bc4e07c2ddcac122b912f17bafaf762f85f79505b363ab7f282ba09f7d",
);
assert.deepEqual(restrict.body.statements.at(-1).expression.arguments.map(compact), [
  "this.ctx",
  "layer=>layer.restrictions.append(compiled)",
  "{label:'tools.restrict()'}",
]);
assert.equal(
  compact(only(layer, (n) => ts.isVariableDeclaration(n) && n.name.getText() === "notify").initializer),
  "options.notify??true",
);
assert.ok(compact(append).includes("constkey=Symbol()data.set(key,value)"));
assert.ok(compact(append).includes("if(!active)returnactive=falsedata.delete(key)"));
const change = member(
  cordis,
  "Fiber",
  "_setEpoch",
  "78b12d134588ceaa809aca74de3d492494de865421035d368411f36fdbfa4a96",
);
assert.ok(compact(change).includes("this.inertia=this._unload()returnFiberState.UNLOADING"));
const empty = member(
  "core/tools/src/index.ts",
  "ToolLayer",
  "isEmpty",
  "d72b935337e664c1ae32271116512915cf53672fff38e2bc5865c50c6091a834",
).body.statements[0].expression;
const prune = cleanup[1].expression;

function adapt(n) {
  if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
    return adapt(n.left) + " && " + adapt(n.right);
  const x = new Map([
    ["scope!==undefined", "hasScope"],
    ["layer.isEmpty()", "empty"],
    ["this.tools.isEmpty()", "toolsEmpty"],
    ["this.restrictions.isEmpty()", "restrictionsEmpty"],
  ]).get(compact(n));
  assert.ok(x, compact(n));
  return x;
}
fs.writeFileSync(
  path.join(out, "RollbackProgram.ts"),
  [
    "function rollbackPrunes(hasScope: boolean, empty: boolean): boolean { return " + adapt(prune) + "; }",
    "function rollbackEmpty(toolsEmpty: boolean, restrictionsEmpty: boolean): boolean { return " +
      adapt(empty) +
      "; }",
    "",
  ].join("\n"),
);
