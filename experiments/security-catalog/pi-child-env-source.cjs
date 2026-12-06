// Extract the environment keys from the operations that actually read,
// delete and write them. Host object enumeration is represented in Lean.
const fs = require("node:fs"),
  path = require("node:path"),
  assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(
  compiler,
);
const { file } = require("./source-fixture.cjs")(compiler, root);
const wire = file("tui/src/program-resume.ts"),
  shell = file("coding-agent/src/utils/shell.ts"),
  bash = file("coding-agent/src/core/tools/bash.ts"),
  main = file("coding-agent/src/main.ts");
const get = (tree, name, hash) => pinned(decl(tree, name), hash);
const lit = (node) => {
  assert.ok(ts.isStringLiteral(node));
  return JSON.stringify(node.text);
};
const take = get(
  wire,
  "takeProgramResumeToken",
  "34fc26f95a685b9d54023895ff6b0b563382c7abd5f2c47fad7566c00e7ef895",
);
const slot = decl(take, "token").initializer.argumentExpression.getText();
assert.equal(
  take.body.statements[1].expression.expression.argumentExpression.getText(),
  slot,
);
const token = lit(decl(wire, slot).initializer);
const shellFunction = get(
  shell,
  "getShellEnv",
  "86ccc2f057e9b49a93aa69a372466fe750794b8e6f307ceb55303c1e31a21f8e",
);
const context = get(
  bash,
  "resolveSpawnContext",
  "96bf136dd84443ea8b0f752616ace4f6a874d07d1916494a2603b28713317d2c",
);
const fields = context.body.statements
  .filter(
    (s) => ts.isExpressionStatement(s) && ts.isDeleteExpression(s.expression),
  )
  .map((s) => {
    const prop = s.expression.expression;
    assert.equal(prop.expression.getText(), "env");
    return JSON.stringify(prop.name.text);
  });
assert.equal(fields.length, 5);
const ops = get(
  bash,
  "createLocalShellOperations",
  "d8eb92fc5d49c12af889fa4845108405c8fb6c09de18bed518c164883ea3add6",
);
const spawn = only(
  ops,
  (n) => ts.isCallExpression(n) && n.expression.getText() === "spawn",
);
const env = spawn.arguments[2].properties.find(
  (p) => p.name.getText() === "env",
).initializer;
const transport = lit(env.condition.right);
const command = lit(
  decl(shell, env.whenTrue.properties[1].name.expression.getText()).initializer,
);
get(
  bash,
  "createShellToolDefinition",
  "d3a68e9a5c4115331466ae057b7543aa7138b0b051e32627799e5f8657882642",
);
get(
  bash,
  "createLocalBashOperations",
  "82aea9fcfaf12be96806ac26b451dab8c566a10c7ffe3a2ec1bef5877d3048ee",
);
const start = get(
  main,
  "main",
  "dde4ca4b9d31cb5b4d32c9a94435bec4e887aa4bb0624e4582aa44317a7a8c01",
);
assert.equal(
  decl(start, "programResumeToken").initializer.getText(),
  "takeProgramResumeToken()",
);
const claim = decl(start, "programResumeToken").end;
assert.ok(
  claim <
    only(
      start,
      (n) =>
        ts.isCallExpression(n) && n.expression.getText() === "runAuthCommand",
    ).pos,
);
assert.ok(
  claim <
    only(
      start,
      (n) =>
        ts.isNewExpression(n) && n.expression.getText() === "InteractiveMode",
    ).pos,
);
// Enumerate the ASCII case variants tested by the source lower-case comparison.
const pathTest = only(
  shellFunction,
  (n) => ts.isBinaryExpression(n) && n.left.getText() === "key.toLowerCase()",
);
let variants = [""];
for (const c of pathTest.right.text) {
  const alphabet = Array.from({ length: 128 }, (_, n) =>
    String.fromCharCode(n),
  ).filter((a) => a.toLowerCase() === c);
  variants = variants.flatMap((start) => alphabet.map((a) => start + a));
}
const names = ["SessionId", "SessionFile", "Provider", "Model", "Thinking"];
const offlineGuard = only(
  start,
  (n) => ts.isIfStatement(n) && n.expression.getText() === "offlineMode",
);
const settings = offlineGuard.thenStatement.statements.map((s) => {
  const op = s.expression;
  assert.equal(op.left.expression.getText(), "process.env");
  return [JSON.stringify(op.left.name.text), lit(op.right)];
});
assert.equal(settings.length, 2);
const code = [
  ...settings.flatMap(([k, v], i) => [
    "function offlineKey" + i + "(): string { return " + k + "; }",
    "function offlineValue" + i + "(): string { return " + v + "; }",
  ]),
  "function childPathName(key: string): boolean { return " +
    variants.map((v) => "key === " + JSON.stringify(v)).join(" || ") +
    "; }",
  "function protectedName(): string { return " + token + "; }",
  "function commandName(): string { return " + command + "; }",
  "function envTransport(transport: string): boolean { return transport === " +
    transport +
    "; }",
  "function sessionField(key: string): boolean { return " +
    fields.map((s) => "key === " + s).join(" || ") +
    "; }",
  ...fields.map(
    (s, i) => "function child" + names[i] + "(): string { return " + s + "; }",
  ),
];
fs.writeFileSync(
  path.join(out, "PiChildEnvProgram.ts"),
  code.join("\n") + "\n",
);
const editor = get(
  file("coding-agent/src/modes/interactive/external-editor.ts"),
  "editInExternalEditor",
  "f07d6d93086a5f537be5bd28c6c3629af42933c200a7ab8c50339c4f6c7dbd23",
);
const editorSpawn = only(
  editor,
  (n) => ts.isCallExpression(n) && n.expression.getText() === "spawn",
);
assert.deepEqual(
  editorSpawn.arguments[2].properties.map((p) => p.name.getText()),
  ["stdio", "shell"],
);
