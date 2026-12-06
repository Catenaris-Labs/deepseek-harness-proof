// Adapt source checks at synchronous effect registration and the unload barrier.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, only, pinned, decl } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, root);
const fiber = file("../vendor/cordis/src/fiber.ts"),
  util = file("../vendor/cordis/src/utils.ts");
const child = file("subagent/subagent/src/child-agent.ts");
const compact = (n) => n.getText().replace(/\s+/g, "");
function node(tree, name, hash) {
  return pinned(
    only(
      tree,
      (n) =>
        (ts.isMethodDeclaration(n) || ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n)) &&
        n.name?.text === name &&
        (ts.isClassDeclaration(n) || n.body),
    ),
    hash,
  );
}
const active = node(fiber, "assertActive", "268486b1a60818e517b7bb31dff3cc4e53713a9bbe8036f611195d00e96bf210");
const effect = node(fiber, "effect", "c159e1507da61ad89762cf00135d1af83e755f1fa6b537a1f03fae779f3be240");
const unload = node(fiber, "_unload", "712d2fab78973962926bb7c4c32e002feea315325c657faeb7720a3d941d8ac1");
node(fiber, "_execute", "67a875bcbd9e5a39fa216da80866c6fd1c70a9db952eb2f553c5b1685904e406");
node(fiber, "runDisposable", "5393104ba8ad35106178ee83ef20f2ee02a7984db5ccae37cd8fea386ad62b59");
const table = node(util, "DisposableList", "94e747a3bc35e48931a130807967e234369a5be87512b8cf116f035c734bbb56");
node(child, "applyChildComposition", "e0486535a5d1f4b10a7a73b0db163876dcf9f2b814face9ba019769a63a5ed40");
const overrides = node(
  child,
  "applyChildOverrides",
  "51b29afead36d3681172b2e8e4d07198dfd332bcfd53c8279fdd700bedd76aee",
);
const mask = overrides.body.statements.at(-1);
assert.ok(ts.isExpressionStatement(mask.thenStatement));
assert.equal(compact(mask.thenStatement), "childCtx.tools.restrict(composition.toolFilter)");
assert.equal(compact(effect.body.statements[0]), "this.assertActive()");
assert.equal(compact(effect.body.statements.at(-1)), "returnwrapper");
const register = only(
  effect,
  (n) => ts.isCallExpression(n) && n.expression.getText() === "this._disposables.push",
);
assert.equal(register.arguments[0].getText(), "wrapper");
const invoke = only(effect, (n) => ts.isCallExpression(n) && n.expression.getText() === "this._execute");
assert.ok(register.pos < invoke.pos);
const grab = only(unload, (n) => ts.isCallExpression(n) && n.expression.getText() === "this._disposables.clear");
assert.ok(unload.body.statements[0].end < grab.pos);
const clear = table.members.find((m) => m.name?.text === "clear");
assert.deepEqual(clear.body.statements.map(compact), [
  "constvalues=[...this.map.values()]",
  "this.map.clear()",
  "returnvalues.reverse()",
]);
const seen = new Map([
  ["this.uid!==null", "hasUid"],
  ["this.state===FiberState.UNLOADING", "unloading"],
  ["composition.toolFilter!==undefined", "present"],
  ["[...this.provisions].some(impl=>impl.dependents.size)", "waiting.some(flag => flag)"],
]);
function adapt(expr) {
  const s = seen.get(compact(expr));
  assert.ok(s, expr.getText());
  return s;
}
const code = [
  "function effectAllows(hasUid: boolean, unloading: boolean): boolean { return " +
    adapt(active.body.statements[0].expression) +
    " && !" +
    adapt(effect.body.statements[1].expression) +
    "; }",
  "function unloadWaits(waiting: boolean[]): boolean { return " +
    adapt(unload.body.statements[0].expression) +
    "; }",
  "function childAddsMask(present: boolean): boolean { return " + adapt(mask.expression) + "; }",
];
const descriptor = file("subagent/subagent/src/descriptor.ts"),
  manager = file("subagent/subagent/src/manager.ts");
const fold = node(
  descriptor,
  "foldSubagentDescriptor",
  "b5c2cf08e54e2968516070ce042ba4119ce88bde7b4e614360d672a2492ad3ee",
);
for (const [name, hash] of Object.entries({
  parseSubagentDescriptor: "d3ed0ec815840f9cfc3efa5809f8d84ab7aed71d9b80e0626370bd35972f9294",
  parseToolFilter: "f96104998baf8f765c5e6aaa9fcf0aa9f26edf31bb49656b47e9e84880f9245b",
  optionalString: "15057676024cc2da00a9bcdcab40aadb7c59cfd54e1d1bad36bfae0c3751bac8",
  optionalStringArray: "1a26718e6fe708c16363c003f0948524247d9781313cb239c7aaecc1cc0e5b72",
  isRecord: "d1ff0f371d5d24f75a6d6a6a266a762da705fba902c74cc65bbd6287e95a3d05",
  assertKnownKeys: "378e1fe52cc41e08f547d24dfa85dd90da532b54931c7a25dc465e2591cdfbca",
}))
  node(descriptor, name, hash);
const restore = node(manager, "restoreTarget", "97a664e000ec4fb299cd38800aab33970750ea90fe55e552012b11cbff3bf5a2");
assert.equal(compact(decl(restore, "ownEvents").initializer), "source.events.slice(source.inheritedEventCount)");
assert.equal(
  only(restore, (n) => ts.isPropertyAssignment(n) && n.name.getText() === "toolFilter").initializer.getText(),
  "descriptor.toolFilter",
);
const target = only(fold, (n) => ts.isArrowFunction(n)).body;
assert.equal(target.left.getText(), "candidate.type");
assert.equal(target.operatorToken.kind, ts.SyntaxKind.EqualsEqualsEqualsToken);
code.push(
  "function ownDescriptorEvent(tag: string): boolean { return tag === " +
    JSON.stringify(target.right.text) +
    "; }",
);
const version = decl(descriptor, "SUBAGENT_DESCRIPTOR_VERSION").initializer;
assert.ok(ts.isNumericLiteral(version));
code.push("function ownDescriptorVersion(): number { return " + version.text + "; }");
function keys(name) {
  let n = decl(descriptor, name).initializer;
  if (ts.isAsExpression(n)) n = n.expression;
  if (ts.isNewExpression(n)) {
    assert.equal(n.expression.getText(), "Set");
    n = n.arguments[0];
  }
  assert.ok(ts.isArrayLiteralExpression(n));
  return n.elements.flatMap((v) => {
    if (ts.isStringLiteral(v)) return [v.text];
    assert.equal(v.expression.getText(), "DESCRIPTOR_BASE_KEYS");
    return keys("DESCRIPTOR_BASE_KEYS");
  });
}
for (const [fn, variable] of [
  ["ownDescriptorKeys", "CONTINUABLE_DESCRIPTOR_KEYS"],
  ["ownFilterKeys", "TOOL_FILTER_KEYS"],
])
  code.push("function " + fn + "(): string[] { return " + JSON.stringify(keys(variable)) + "; }");
fs.writeFileSync(path.join(out, "EffectOwnerProgram.ts"), code.join("\n") + "\n");

// Compose the exact object literal constructed by startLocalNamed with the
// candidate that snapshotSubagentDescriptor passes to the JSON copier.
const start = node(manager, "startLocalNamed", "6feae3b1674ce40000593af8f86468f3eb68b0134f90511725c4cecfb447c496");
const snapshot = node(
  descriptor,
  "snapshotSubagentDescriptor",
  "07943b45d40f9ae7b23172acb4ffda5dc74fe730691a632683d3e0c6adf9f860",
);
const args = decl(start, "descriptor").initializer.arguments[0];
const candidate = decl(snapshot, "candidate").initializer;
assert.equal(compact(decl(snapshot, "snapshot").initializer), "snapshotJsonValue(candidate)");
const primitive = new Map([
  ["spec.provider", "(some (.str provider))"],
  ["spec.label", "(some (.str label))"],
  ["agentProvider", "(p.map Lean.Json.str)"],
  ["agentModel", "(m.map Lean.Json.str)"],
  ["agentReasoningEffort", "(effort.map Lean.Json.str)"],
]);
function fields(obj, value) {
  const out = new Map();
  for (const prop of obj.properties) {
    let row = prop,
      source;
    if (ts.isSpreadAssignment(prop)) {
      const expr = prop.expression;
      assert.ok(
        ts.isConditionalExpression(expr) &&
          ts.isObjectLiteralExpression(expr.whenFalse) &&
          expr.whenFalse.properties.length === 0,
      );
      assert.ok(ts.isObjectLiteralExpression(expr.whenTrue) && expr.whenTrue.properties.length === 1);
      row = expr.whenTrue.properties[0];
      source = row.initializer ?? row.name;
      assert.equal(compact(expr.condition), compact(source) + "!==undefined");
    } else source = row.initializer;
    assert.ok(ts.isPropertyAssignment(row) || ts.isShorthandPropertyAssignment(row));
    const k = row.name.text;
    assert.ok(!out.has(k));
    out.set(
      k,
      ts.isStringLiteral(source) ? "(some (.str " + JSON.stringify(source.text) + "))" : value(source.getText()),
    );
  }
  return out;
}
const caller = fields(args, (expr) => {
  if (!primitive.has(expr)) throw Error(expr);
  return primitive.get(expr);
});
const saved = fields(candidate, (expr) => {
  if (expr === "SUBAGENT_DESCRIPTOR_VERSION") return "(some (Lean.toJson Pure.ownDescriptorVersion))";
  assert.match(expr, /^input\.[A-Za-z]+$/);
  return caller.get(expr.slice(6)) ?? "none";
});
const values = [...saved].map(([key, expr]) => "(" + JSON.stringify(key) + "," + expr + ")").join(",\n    ");
fs.writeFileSync(
  path.join(out, "FreshRestrictionSource.lean"),
  [
    "import «EffectOwnerProgram.types»",
    "import Lean.Data.Json",
    "namespace HarnessSecurity.RestoredRestriction",
    "def freshRecord (provider label : String) (p m effort : Option String) : Lean.Json :=",
    "  let fields : List (String × Option Lean.Json) := [" + values + "]",
    "  Lean.Json.mkObj (fields.filterMap (fun (k,v) => v.map (fun x => (k,x))))",
    "end HarnessSecurity.RestoredRestriction",
    "",
  ].join("\n"),
);
