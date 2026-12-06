// Lower the allowlist and option arities of the pinned CLI. Only consumption
// of the next token and capture of the original slice affect resumeFlags.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(
  compiler,
);
const { file } = require("./source-fixture.cjs")(compiler, root);
const cli = file("coding-agent/src/cli/args.ts");
const parse = pinned(
  decl(cli, "parseArgs"),
  "e04a8c9312d88239d817f94f18d0e1c6351db28ea9cc0099be81a0ff50beca3c",
);
const allow = decl(cli, "RESUME_FLAGS").initializer.arguments[0].elements.map(
  (x) => {
    assert.ok(ts.isStringLiteral(x));
    return x.text;
  },
);
assert.ok(!allow.includes("--api-key"));
const loop = only(parse, ts.isForStatement);
const groups = new Map();
for (
  let branch = loop.statement.statements[2];
  branch && ts.isIfStatement(branch);
  branch = branch.elseStatement
) {
  const names = [];
  function visit(n) {
    if (
      ts.isBinaryExpression(n) &&
      n.left.getText() === "arg" &&
      n.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken &&
      ts.isStringLiteral(n.right)
    )
      names.push(n.right.text);
    ts.forEachChild(n, visit);
  }
  visit(branch.expression);
  if (!names.length) continue;
  const first = names[0];
  let kind = /\+\+i|i\+\+/.test(branch.thenStatement.getText())
    ? "pair"
    : "single";
  if (["--mode", "--tui-mode", "--use-theme"].includes(first)) kind = "nonDash";
  if (first === "--list-models") kind = "word";
  if (first === "--print") kind = "message";
  for (const n of names) {
    assert.ok(!groups.has(n));
    groups.set(n, kind);
  }
}
assert.ok(allow.every((n) => groups.has(n)));
assert.equal(groups.get("--api-key"), "pair");
const cond = (names) =>
  names.map((s) => "arg === " + JSON.stringify(s)).join(" || ");
const program = [
  "function resumeAllowed(arg: string): boolean { return " +
    cond(allow) +
    "; }",
  "function resumeKind(arg: string): string {",
];
for (const k of new Set(groups.values())) {
  program.push(
    "if (" +
      cond([...groups.keys()].filter((n) => groups.get(n) === k)) +
      ") return " +
      JSON.stringify(k) +
      ";",
  );
}
program.push('return "other";', "}");
fs.writeFileSync(
  path.join(out, "PiResumeProgram.ts"),
  program.join("\n") + "\n",
);
// These whole functions are manually translated in PiResumeTerminal.lean.
// Pin their ASTs as well as the parser-to-reporter handoff.
const mode = file("coding-agent/src/modes/interactive/interactive-mode.ts");
pinned(
  decl(mode, "getProgramResumeCommand"),
  "a289b29faa9c645a8a4530717330daa53eb1b11228b7e6798fc979199cb02d49",
);
assert.ok(
  mode.text.includes(
    "getProgramResumeCommand(this.sessionManager, options.programResumeFlags ?? [])",
  ),
);
assert.ok(
  file("coding-agent/src/main.ts").text.includes(
    "programResumeFlags: parsed.resumeFlags",
  ),
);
const reporter = file(
  "coding-agent/src/modes/interactive/program-resume-reporter.ts",
);
pinned(
  only(
    reporter,
    (n) => ts.isClassDeclaration(n) && n.name.text === "ProgramResumeReporter",
  ),
  "0ef68513aa8f76dfbf6e82896cb7c4042f5175c5176d5a022677bbdeafec45d9",
);
const wire = file("tui/src/program-resume.ts");
for (const [name, hash] of Object.entries({
  formatProgramResume:
    "8fee871e925a38fcea8aad1f6c9d4bf8eaca19a59ba732ab00ba09cd59d165e2",
  formatProgramResumeClear:
    "1783270bf50ac557235309e9712019fb653317a2e84af5f4ac8c707c8a222da5",
  formatReport:
    "4f5b4fcbff59c054131474df6aeead6e59eb4f5784a60e6f55f50ffbdaea695b",
  isReportableCommand:
    "4cde6b6c05e2aa530ca47654503dc74e9caeff8a5cfe9c5ad9f7dfa61374f2ad",
  isReportableText:
    "b633d2c1ba75b27dcd803e07b7bbbfd8a8614f4c9fe99ae923feb3a98a94d8f4",
  encodeText:
    "7e5eb5f4638be55955437338e1217a3a4cb22283e34eef081cd8bc23a73bfc71",
}))
  pinned(decl(wire, name), hash);
assert.equal(decl(wire, "MAX_ARGV_ELEMENTS").initializer.text, "64");
assert.equal(decl(wire, "MAX_SEQUENCE_BYTES").initializer.text, "2048");
assert.equal(
  decl(wire, "CONTROL_CHARACTER").initializer.getText(),
  String.raw`/[\u0000-\u001f\u007f-\u009f]/`,
);
pinned(
  decl(mode, "getResumeArgs"),
  "0010291337839144b4fe1e48fc1757040b80217480dcbaac24feca3a86d565df",
);
