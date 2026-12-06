// Execute the pinned parser, command builder, reporter and formatter. Only the
// session base argv, directory identity, clock, process and terminal are fixtures.
const fs = require("node:fs"),
  path = require("node:path"),
  crypto = require("node:crypto");
const assert = require("node:assert/strict");
const [compiler, root, out] = process.argv.slice(2);
const { file, load, declarations } = require("./source-fixture.cjs")(
  compiler,
  root,
);
function get(loc, names, bindings = {}) {
  return load(
    declarations(file(loc + ".ts"), names),
    "{" + names.join(",") + "}",
    bindings,
  );
}
const prefix = "coding-agent/src/";
const helper = get(prefix + "core/settings-manager", [
  "isToolModifier",
  "getToolListError",
]);
const { parseArgs, RESUME_FLAGS } = get(
  prefix + "cli/args",
  [
    "RESUME_FLAGS",
    "parseArgs",
    "isValidThinkingLevel",
    "normalizeSessionName",
    "VALID_THINKING_LEVELS",
  ],
  helper,
);
const proc = { pid: 42, cwd: () => "/work" };
const { getProgramResumeCommand } = get(
  prefix + "modes/interactive/interactive-mode",
  ["getProgramResumeCommand"],
  {
    getResumeArgs: (m) => m.base,
    pathsEqual: (a, b) => a === b,
    process: proc,
  },
);
const hashes = new Map();
function createHash(algorithm) {
  assert.equal(algorithm, "sha256");
  return {
    update(input, encoding) {
      return {
        digest(style) {
          const value = crypto
            .createHash(algorithm)
            .update(input, encoding)
            .digest(style);
          hashes.set(input, value);
          return value;
        },
      };
    },
  };
}
const wire = get(
  "tui/src/program-resume",
  [
    "MAX_SEQUENCE_BYTES",
    "MAX_ARGV_ELEMENTS",
    "CONTROL_CHARACTER",
    "formatProgramResume",
    "formatProgramResumeClear",
    "formatReport",
    "isReportableText",
    "isReportableCommand",
    "encodeText",
  ],
  { createHash, isAbsolute: path.posix.isAbsolute },
);
const { ProgramResumeReporter } = get(
  prefix + "modes/interactive/program-resume-reporter",
  ["ProgramResumeReporter"],
  { ...wire, process: proc, Date: { now: () => 7000 } },
);
const text = (s) =>
  JSON.stringify(s).replace(/\\u00([0-9a-f]{2})/g, (_, h) => "\\x" + h);
const list = (xs) => "[" + xs.map(text).join(",") + "]";
const lines = [
  "import PiResumeTerminal",
  "open HarnessSecurity.PiResumePrivacy",
  "private def parserCheck (cases : List (List String × List String)) : Bool :=",
  "  cases.all fun (raw, expected) => resumeFlags raw == expected",
];
const cases = [];
for (const name of new Set([
  ...RESUME_FLAGS,
  "--api-key",
  "--provider",
  "--model",
  "--session",
  "--session-dir",
  "--session-id",
  "--fork",
  "--thinking",
  "--export",
  "--name",
  "-n",
  "--mode",
  "--use-theme",
  "--list-models",
  "--tui-mode",
  "--print",
  "-p",
  "--extra",
  "--extra=yes",
  "-z",
  "@a",
  "--",
])) {
  for (const next of [
    "",
    "--api-key",
    "--no-tools",
    "--",
    "---",
    "@file",
    "é🐈",
  ]) {
    cases.push([name, next, "--api-key", "--approve", "-xt", "write", name]);
  }
}
for (let i = 0; i < cases.length; i += 12) {
  const entries = cases
    .slice(i, i + 12)
    .map(
      (raw) => "(" + list(raw) + "," + list(parseArgs(raw).resumeFlags) + ")",
    );
  lines.push("#guard parserCheck [" + entries.join(",") + "]");
}
// Test the session-base boundary separately, using the actual getResumeArgs.
let agentDir;
const { getResumeArgs } = get(
  prefix + "modes/interactive/interactive-mode",
  ["getResumeArgs"],
  {
    fs: { existsSync: () => existsOnDisk },
    APP_NAME: "pi",
    usesDefaultAgentDir: () => agentDir === undefined,
    resolvePath: (x) => path.posix.resolve("/work", x),
    getAgentDir: () => agentDir,
    path: path.posix,
    pathsEqual: (a, b) => a === b,
  },
);
let existsOnDisk;
let sessionCases = 0;
for (const persisted of [false, true])
  for (const exists of [false, true])
    for (const filename of ["", "/sessions/s.json", "/else/s.json"])
      for (const agent of [undefined, "config"])
        for (const custom of ["", "/other"]) {
          agentDir = agent;
          existsOnDisk = exists;
          const actual = getResumeArgs({
            isPersisted: () => persisted,
            getSessionFile: () => filename,
            getCustomSessionDir: () => custom,
            getSessionDir: () => "/sessions",
            getSessionId: () => "s",
          });
          const session =
            "⟨" +
            [
              persisted,
              text(filename),
              exists,
              agent ? '(some "/work/config")' : "none",
              text(custom),
              path.posix.dirname(filename) === "/sessions",
              text("s"),
            ].join(",") +
            "⟩";
          lines.push(
            '#guard baseArgs "pi" ' +
              session +
              " == " +
              (actual ? "some " + list(actual) : "none"),
          );
          sessionCases++;
        }
const batches = [];
function run(raw, base = ["pi", "--session", "s"], cwd = "/work") {
  const flags = parseArgs(raw).resumeFlags,
    output = [],
    ticks = [];
  let current;
  const reporter = new ProgramResumeReporter(
    "fixture-token",
    () => ({ write: (s) => output.push(s) }),
    () => getProgramResumeCommand(current, flags),
  );
  const tick = (action, argv, dir) => {
    current = { base: argv, getCwd: () => dir };
    ticks.push(
      '⟨⟨42,7,"fixture-token"⟩,' +
        (argv ? "(some " + list(argv) + ")" : "none") +
        "," +
        text(dir) +
        "," +
        (dir === "/work") +
        ",." +
        action +
        "⟩",
    );
    reporter[
      { ifNone: "reportIfNone", again: "reportAgain" }[action] ?? action
    ]();
  };
  tick("ifNone", undefined, cwd);
  tick("ifNone", base, cwd);
  tick("report", base, cwd);
  tick("again", base, cwd);
  tick("report", base, "/else");
  tick("report", undefined, cwd);
  tick("report", base, cwd);
  tick("clear", base, cwd);
  tick("clear", base, cwd);
  batches.push(
    "#guard writes digestFixture (resumeFlags " +
      list(raw) +
      ") none [" +
      ticks.join(",") +
      "] == " +
      list(output),
  );
  return output;
}
const reference = run(["-t", "read", "--api-key", "ordinary", "--no-mcp"]);
for (const value of [
  "",
  "--",
  "--tools",
  "--api-key",
  "@file",
  "é🐈",
  "a\nb",
]) {
  assert.deepEqual(
    run(["-t", "read", "--api-key", value, "--no-mcp"]),
    reference,
  );
}
for (const raw of [
  [],
  ["--api-key", "--approve", "--api-key", "-t"],
  ["--", "--no-tools"],
  ["--system-prompt", "--api-key", "--theme", "é🐈"],
  ["--no-tools", "--tools", "-xt"],
  ["--theme", "a\nb"],
  ["--theme", "a".repeat(1600)],
  ["--no-tools", ...Array(60).fill("-nt")],
  ["--no-tools", ...Array(61).fill("-nt")],
])
  run(raw);
run([], ["./pi"]);
run([], ["/bin/pi"], "relative");
lines.push(
  "private def digestFixture (input : String) : String :=",
  "  (" +
    "([" +
    [...hashes].map(([s, h]) => "(" + text(s) + "," + text(h) + ")").join(",") +
    '] : List (String × String)).lookup input).getD "unexpected digest input"',
);
fs.writeFileSync(
  path.join(out, "PiResumeObservations.lean"),
  [...lines, ...batches].join("\n") + "\n",
);
console.log(
  cases.length +
    " parser observations, " +
    sessionCases +
    " session bases, " +
    batches.length +
    " nine-action terminal schedules",
);
