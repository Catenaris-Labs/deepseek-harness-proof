// The surrounding loader is a manual translation of this pinned method. Lower
// its remaining shape tests from the AST into the shared expression interpreter.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const fixture = require("./source-fixture.cjs")(compiler, pi);
const tree = fixture.file("coding-agent/src/core/auth-storage.ts");
const owner = only(tree, (n) => ts.isClassDeclaration(n) && n.name?.text === "ReadOnlyAuthStorage");
const load = pinned(decl(owner, "load"), "d629c23177fcedbdb6034c7558104669189cbf824334d2c6ca74e88ffc6c08de");
const loop = only(load, ts.isForOfStatement);
const condition = (node) => node.expression;
const text = (x) => x.getText().replace(/\s+/g, "");
const definitions = [];
function predicate(name, expr, atoms) {
  const seen = new Set();
  function lower(n) {
    if (ts.isParenthesizedExpression(n)) return lower(n.expression);
    const key = text(n);
    if (Object.hasOwn(atoms, key)) {
      seen.add(atoms[key]);
      return "(.value " + atoms[key] + ")";
    }
    if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.ExclamationToken)
      return "(.neg " + lower(n.operand) + ")";
    if (ts.isBinaryExpression(n)) {
      const op = { "||": "either", "&&": "both" }[n.operatorToken.getText()];
      if (op) return "(." + op + " " + lower(n.left) + " " + lower(n.right) + ")";
    }
    throw Error("Unmodeled credential predicate: " + n.getText());
  }
  const body = lower(expr);
  assert.equal(seen.size, Object.keys(atoms).length);
  definitions.push(
    "def " + name + " (" + Object.values(atoms).join(" ") + " : Bool) : Bool := (" + body + " : Expr Bool).eval",
  );
}
for (const [name, node, x] of [
  ["rootInvalid", load.body.statements[3], "parsed"],
  ["rowInvalid", loop.statement.statements[0], "credential"],
]) {
  assert.ok(ts.isIfStatement(node));
  predicate(name, condition(node), {
    ["typeof" + x + '!=="object"']: "notObject",
    [x + "===null"]: "isNull",
    ["Array.isArray(" + x + ")"]: "array",
  });
}
predicate("keyOK", decl(loop, "validKey").initializer, {
  "value.key===undefined": "absent",
  'typeofvalue.key==="string"': "stringValue",
});
predicate("environmentOK", decl(loop, "validEnv").initializer, {
  "value.env===undefined": "absent",
  'typeofvalue.env==="object"': "objectValue",
  "value.env!==null": "notNull",
  "Array.isArray(value.env)": "array",
  'Object.values(value.env).every((entry)=>typeofentry==="string")': "allStrings",
});
function message(name, expr, variable) {
  const err = expr.expression;
  assert.ok(ts.isThrowStatement(expr) && ts.isNewExpression(err) && err.expression.getText() === "Error");
  const lit = err.arguments[0];
  if (!variable) {
    assert.ok(ts.isStringLiteral(lit));
    definitions.push("def " + name + " : String := " + JSON.stringify(lit.text));
  } else {
    assert.ok(ts.isTemplateExpression(lit) && lit.templateSpans.length === 1);
    assert.equal(text(lit.templateSpans[0].expression), variable);
    definitions.push(
      "def " +
        name +
        " (s : String) : String := " +
        JSON.stringify(lit.head.text) +
        " ++ s ++ " +
        JSON.stringify(lit.templateSpans[0].literal.text),
    );
  }
}
message("rootMessage", load.body.statements[3].thenStatement.statements[0]);
message("rowMessage", loop.statement.statements.at(-1), "providerId");
message(
  "readMessage",
  load.body.statements[2].catchClause.block.statements.at(-1),
  "errorinstanceofError?error.message:String(error)",
);
fs.writeFileSync(
  path.join(out, "PiReadonlyPredicates.lean"),
  [
    "import ProjectionExpr",
    "namespace HarnessSecurity.PiReadonly.Predicates",
    "open Projection",
    ...definitions,
    "end HarnessSecurity.PiReadonly.Predicates",
    "",
  ].join("\n"),
);
