// Lower complete upstream list method bodies into a typed, single-live-value IR.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const crypto = require("node:crypto");
const [compiler, pi, dsh, out] = process.argv.slice(2);
const { ts, parse, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const pins = require("./sources.json");
const names = [
  ["piReadOnly", "pi", "packages/coding-agent/src/core/auth-storage.ts", "ReadOnlyAuthStorage", "list"],
  ["piStored", "pi", "packages/coding-agent/src/core/auth-storage.ts", "AuthStorage", "list"],
  [
    "dshLocal",
    "dsh",
    "packages/credentials/credentials-local/src/index.ts",
    "LocalCredentialProvider",
    "listRecords",
  ],
];

function lower(method) {
  const ops = [];
  const reserved = new Set(["Object", "Promise", "parseCredentialKey"]);
  let stage = "entry",
    live,
    finished = false;
  const option = method.parameters[0]?.name.getText();
  assert.ok(method.parameters.length <= 1 && method.body && !method.asteriskToken);
  if (method.modifiers?.some((m) => ![ts.SyntaxKind.AsyncKeyword, ts.SyntaxKind.OverrideKeyword].includes(m.kind)))
    reject(method);
  if (option !== undefined) {
    const param = method.parameters[0];
    if (!ts.isIdentifier(param.name) || param.initializer || param.dotDotDotToken || reserved.has(option))
      reject(param);
    reserved.add(option);
  }
  function reject(n) {
    throw Error("Unsupported credential list syntax: " + n.getText());
  }
  function access(n) {
    return ts.isPropertyAccessExpression(n) && !n.questionDotToken;
  }
  function property(n, object, name) {
    return access(n) && n.expression.getText() === object && n.name.text === name;
  }
  function operation(op, before, after) {
    assert.equal(stage, before, op);
    ops.push(op);
    stage = after;
  }
  function fields(callback) {
    if (!ts.isArrowFunction(callback) || callback.modifiers || callback.parameters.length !== 1) reject(callback);
    const param = callback.parameters[0],
      binding = param.name;
    if (
      !ts.isArrayBindingPattern(binding) ||
      binding.elements.length !== 2 ||
      param.initializer ||
      param.dotDotDotToken
    )
      reject(param);
    const [key, record] = binding.elements.map((e) => {
      if (
        !ts.isBindingElement(e) ||
        !ts.isIdentifier(e.name) ||
        e.initializer ||
        e.propertyName ||
        e.dotDotDotToken
      )
        reject(e);
      return e.name.text;
    });
    assert.notEqual(key, record);
    if (reserved.has(key) || reserved.has(record)) reject(binding);
    let obj = callback.body;
    while (ts.isParenthesizedExpression(obj)) obj = obj.expression;
    if (!ts.isObjectLiteralExpression(obj)) reject(obj);
    const seen = new Set();
    const cols = obj.properties.map((p) => {
      if (!(ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) || !ts.isIdentifier(p.name))
        reject(p);
      const label = p.name.text;
      if (label === "__proto__" || seen.has(label) || p.objectAssignmentInitializer) reject(p);
      seen.add(label);
      const x = p.initializer ?? p.name;
      let field;
      if (ts.isIdentifier(x) && x.text === key) field = ".key";
      else if (access(x) && x.expression.getText() === record) field = ".property " + JSON.stringify(x.name.text);
      else if (
        ts.isCallExpression(x) &&
        !x.questionDotToken &&
        x.expression.getText() === "parseCredentialKey" &&
        x.arguments.length === 1 &&
        x.arguments[0].getText() === key
      )
        field = ".parsedKey";
      else reject(x);
      return "(" + JSON.stringify(label) + ", " + field + ")";
    });
    return "[" + cols.join(", ") + "]";
  }
  function expression(n) {
    if (ts.isIdentifier(n) && n.text === live) return;
    if (
      ts.isArrayLiteralExpression(n) &&
      n.elements.length === 1 &&
      ts.isSpreadElement(n.elements[0]) &&
      property(n.elements[0].expression, "this", "records")
    ) {
      operation(".read .localMap", "entry", "records");
      return;
    }
    if (!ts.isCallExpression(n) || n.questionDotToken || n.arguments.length !== 1) reject(n);
    const f = n.expression,
      arg = n.arguments[0];
    if (property(f, "Object", "entries")) {
      if (arg.getText() === "this.load()") operation(".read .piLoad", "entry", "records");
      else if (
        ts.isAwaitExpression(arg) &&
        ts.isCallExpression(arg.expression) &&
        !arg.expression.questionDotToken &&
        property(arg.expression.expression, "this", "readLatestData") &&
        arg.expression.arguments.length === 1 &&
        arg.expression.arguments[0].getText() === option
      )
        operation(".read .piLatest", "entry", "records");
      else reject(arg);
    } else if (access(f) && f.name.text === "map") {
      expression(f.expression);
      operation(".project " + fields(arg), "records", "listed");
    } else if (property(f, "Promise", "resolve")) {
      expression(arg);
      operation(".resolve", "listed", "listed");
    } else reject(n);
  }
  for (const s of method.body.statements) {
    if (finished) reject(s);
    if (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const) {
      const ds = s.declarationList.declarations;
      if (ds.length !== 1 || !ts.isIdentifier(ds[0].name) || !ds[0].initializer || reserved.has(ds[0].name.text))
        reject(s);
      expression(ds[0].initializer);
      live = ds[0].name.text;
      reserved.add(live);
    } else if (
      ts.isExpressionStatement(s) &&
      option &&
      s.expression.getText() === option + "?.signal?.throwIfAborted()"
    ) {
      ops.push(".guardSignal");
    } else if (ts.isReturnStatement(s) && s.expression) {
      expression(s.expression);
      assert.equal(stage, "listed");
      finished = true;
    } else reject(s);
  }
  assert.ok(finished);
  const asyncDecl = !!method.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword);
  return "⟨" + asyncDecl + ", " + ops.reduceRight((tail, op) => "(" + op + " " + tail + ")", ".finish") + "⟩";
}

const defs = names.map(([name, project, file, owner, member]) => {
  const bytes = fs.readFileSync(path.join(project === "pi" ? pi : dsh, file));
  assert.equal(crypto.createHash("sha256").update(bytes).digest("hex"), pins[project + ":" + file]);
  const cls = only(parse(bytes.toString()), (n) => ts.isClassDeclaration(n) && n.name?.text === owner);
  const m = only(cls, (n) => ts.isMethodDeclaration(n) && n.name.getText() === member);
  return "def " + name + " : Method := " + lower(m);
});
fs.writeFileSync(
  path.join(out, "CredentialListSource.lean"),
  [
    "import CredentialListIR",
    "namespace HarnessSecurity.CredentialListIR",
    ...defs,
    "end HarnessSecurity.CredentialListIR",
    "",
  ].join("\n"),
);
