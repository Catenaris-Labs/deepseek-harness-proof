// Execute the projected functions with Node, then compare the results in Lean.
const fs = require("node:fs");
const vm = require("node:vm");
const assert = require("node:assert/strict");
const [compiler, output, ...inputs] = process.argv.slice(2);
const { ts, parse, projectedType, leanType } = require("./source.cjs")(compiler);
function value(t, x) {
  if (t.endsWith("[]"))
    return "(#[" + x.map((y) => value(t.slice(0, -2), y)).join(",") + "] : " + leanType(t) + ")";
  if (typeof x !== t || (t === "number" && !Number.isSafeInteger(x))) throw Error("Unexpected observed " + t);
  return "(" + JSON.stringify(x) + " : " + leanType(t) + ")";
}
// The instrumented twin checks every evaluated arithmetic result and argument.
// Its run records the numeric domain; expected results come from the untouched JS.
function emit(text, checked) {
  const transformers = checked
    ? {
        before: [
          (context) => (root) => {
            function visit(node) {
              const arithmetic =
                ts.isBinaryExpression(node) && ["+", "-", "*", "%"].includes(node.operatorToken.getText());
              const negation = ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken;
              const n = ts.visitEachChild(node, visit, context);
              return arithmetic || negation
                ? ts.factory.createCallExpression(ts.factory.createIdentifier("__exact"), undefined, [n])
                : n;
            }
            return ts.visitNode(root, visit);
          },
        ],
      }
    : undefined;
  return ts.transpileModule(text, { compilerOptions: { target: ts.ScriptTarget.ES2022 }, transformers })
    .outputText;
}
function samples(fun) {
  const texts = new Set(["", "other", "雪😀"]),
    nums = new Set([0, 1, -1, Number.MAX_SAFE_INTEGER, Number.MIN_SAFE_INTEGER]);
  function scan(node) {
    if (ts.isStringLiteral(node)) texts.add(node.text);
    if (ts.isNumericLiteral(node))
      for (const d of [-1, 0, 1]) {
        const n = Number(node.text) + d;
        if (Number.isSafeInteger(n)) nums.add(n);
      }
    ts.forEachChild(node, scan);
  }
  scan(fun.body);
  const pools = { boolean: [false, true], string: [...texts], number: [...nums] };
  const types = fun.parameters.map((p) => projectedType(p.type));
  for (const t of types)
    if (t.endsWith("[]")) {
      const vals = pools[t.slice(0, -2)];
      pools[t] = [[], [vals[0]], [...vals], [vals[0], vals[0]]];
    }
  const lists = types.map((t) => pools[t]);
  const rows = new Map();
  function add(xs) {
    rows.set(JSON.stringify(xs), xs);
  }
  add(lists.map((xs) => xs[0]));
  for (let j = 0; j < lists.length; j++)
    for (const v of lists[j]) add(lists.map((xs, i) => (i === j ? v : xs[0])));
  for (let j = 0; j < Math.max(0, ...lists.map((xs) => xs.length)); j++)
    add(lists.map((xs, i) => xs[(j + i) % xs.length]));
  if (types.length <= 4 && types.every((t) => t === "boolean"))
    for (let n = 0; n < 2 ** types.length; n++) add(types.map((_, i) => Boolean(n & (1 << i))));
  return [...rows.values()];
}
const lines = [
  "import ProjectionBodies",
  "namespace HarnessSecurity.ProjectionObservations",
];
const overflow = {};
let count = 0,
  accepted = 0,
  outside = 0;
for (const file of inputs) {
  const text = fs.readFileSync(file, "utf8"),
    tree = parse(text);
  const js = vm.createContext({}),
    instrumented = vm.createContext({
      __exact(x) {
        if (typeof x === "number" && !Number.isSafeInteger(x)) throw overflow;
        return x;
      },
    });
  vm.runInContext(emit(text, false), js);
  vm.runInContext(emit(text, true), instrumented);
  for (const f of tree.statements) {
    const name = f.name.text,
      ret = projectedType(f.type),
      types = f.parameters.map((p) => projectedType(p.type));
    const checks = [];
    const acceptedBefore = accepted;
    for (const args of samples(f)) {
      const actual = js[name](...args);
      const xs = types.map((t, i) => "(.value " + value(t, args[i]) + ")");
      const model = "(" + ["ProjectedBodies.«" + name + "»", ...xs].join(" ") + ").checked";
      try {
        assert.equal(JSON.stringify(instrumented[name](...args)), JSON.stringify(actual));
      } catch (e) {
        if (e !== overflow) throw e;
        outside++;
        checks.push(model + " == none");
        continue;
      }
      checks.push(model + " == some " + value(ret, actual));
      accepted++;
    }
    if (acceptedBefore === accepted) throw Error("No in-domain observation for " + name);
    lines.push("#guard [" + checks.join(",\n  ") + "].all id");
    count++;
  }
}
lines.push("end HarnessSecurity.ProjectionObservations", "");
fs.writeFileSync(output, lines.join("\n"));
console.log(
  count +
    " functions, " +
    accepted +
    " exact-domain JS results, " +
    outside +
    " runs outside the safe-integer domain",
);
