// Translate the complete comparator. Heap primitives are supplied by the
// calling Lean module. Reject source expressions outside this small grammar.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function extract(compiler, root, out) {
  const {ts, decl} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler, root);
  const tree = file("credentials/credentials-local/src/index.ts");
  const fn = decl(tree, "sameJsonValue");
  const compact = node => node.getText().replace(/\s+/g, "");
  const primitives = new Map([
    ["left===right", "identical"], ["typeofleft!=='object'", "!leftObject"],
    ["typeofright!=='object'", "!rightObject"], ["left===null", "leftNull"],
    ["right===null", "rightNull"], ["Array.isArray(left)!==Array.isArray(right)", "leftArray != rightArray"],
    ["leftKeys.length!==rightKeys.length", "keys.length != rightCount"],
  ]);
  function condition(node) {
    if (primitives.has(compact(node))) return primitives.get(compact(node));
    assert.ok(ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.BarBarToken);
    return "(" + condition(node.left) + " || " + condition(node.right) + ")";
  }
  const body = [];
  const keyReads = [];
  for (const statement of fn.body.statements) {
    if (ts.isIfStatement(statement)) {
      assert.ok(!statement.elseStatement && ts.isReturnStatement(statement.thenStatement));
      const result = compact(statement.thenStatement.expression);
      assert.ok(["true","false"].includes(result));
      body.push("  if " + condition(statement.expression) + " then " + result + " else");
    } else if (ts.isVariableStatement(statement)) {
      keyReads.push(compact(statement));
    } else {
      assert.ok(ts.isReturnStatement(statement) && statement === fn.body.statements.at(-1));
      assert.equal(compact(statement.expression), "leftKeys.every(key=>keyinright&&sameJsonValue((leftasRecord<string,unknown>)[key],(rightasRecord<string,unknown>)[key]))");
      body.push("  keys.all (fun k => (read k).any (next k))");
    }
  }
  assert.deepEqual(keyReads, ["constleftKeys=Object.keys(left)", "constrightKeys=Object.keys(right)"]);
  fs.writeFileSync(path.join(out, "RecordEqualityProgram.lean"), [
    "namespace HarnessSecurity.RecordEqualityProgram",
    "def compareStep {κ ν : Type} (identical leftObject rightObject leftNull rightNull leftArray rightArray : Bool)",
    "    (keys : List κ) (rightCount : Nat) (read : κ → Option ν) (next : κ → ν → Bool) : Bool :=",
    ...body, "end HarnessSecurity.RecordEqualityProgram", ""
  ].join("\n"));
};
