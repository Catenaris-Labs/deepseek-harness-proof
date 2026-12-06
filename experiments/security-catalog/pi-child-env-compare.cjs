// Execute original Pi functions against synthetic startup environments.
// Capture the actual spawn options. Sample launches also transfer that exact
// env to a local Node child that only reads fixture keys.
const assert = require("node:assert/strict"),
  fs = require("node:fs"),
  path = require("node:path");
const { spawnSync } = require("node:child_process");
const [compiler, root, out] = process.argv.slice(2);
const { file, declarations, load } = require("./source-fixture.cjs")(
  compiler,
  root,
);
const src = "coding-agent/src/",
  bash = src + "core/tools/bash",
  shell = src + "utils/shell";
function get(loc, names, bindings = {}) {
  return load(
    declarations(file(loc + ".ts"), names),
    "{" + names.join(",") + "}",
    bindings,
  );
}
const proc = { env: {}, platform: "linux" },
  bin = "/fixture/bin",
  key = "OSC7577_TOKEN";
const { takeProgramResumeToken } = get(
  "tui/src/program-resume",
  ["PROGRAM_RESUME_TOKEN_ENV", "takeProgramResumeToken"],
  { process: proc },
);
const { getShellEnv, SHELL_COMMAND_ENV_VAR } = get(
  shell,
  ["getShellEnv", "SHELL_COMMAND_ENV_VAR"],
  { process: proc, getBinDir: () => bin, delimiter: ":" },
);
const { resolveSpawnContext } = get(bash, ["resolveSpawnContext"], {
  getShellEnv,
});
const { applyAgentDirArg } = get(
  src + "cli/agent-dir-arg",
  ["takeAgentDirArg", "applyAgentDirArg"],
  { process: proc },
);
let claims = [],
  dispatches = 0;
const { main } = get(src + "main", ["main"], {
  process: proc,
  resetTimings() {},
  applyAgentDirArg,
  takeProgramResumeToken() {
    const value = takeProgramResumeToken();
    claims.push(value);
    return value;
  },
  validateThemeJson: () => true,
  setThemeJsonValidator() {},
  builtInExtensions: [],
  isTruthyEnvFlag: () => false,
  runAuthCommand: async () => {
    assert.ok(!Object.hasOwn(proc.env, key));
    dispatches++;
    return true;
  },
});
const boundary = new Error("captured spawn");
let launchOptions, transport;
const { createLocalShellOperations } = get(
  bash,
  ["createLocalShellOperations"],
  {
    process: proc,
    SHELL_COMMAND_ENV_VAR,
    resolveTimeoutMs: () => undefined,
    fsAccess: async () => {},
    constants: { F_OK: 0 },
    getShellEnv,
    spawn: (program, args, opts) => {
      launchOptions = { program, args, ...opts };
      throw boundary;
    },
  },
);
const ops = createLocalShellOperations("bash", () => ({
  shell: "/bin/sh",
  args: ["-c"],
  commandTransport: transport,
}));
const { createShellToolDefinition } = get(bash, ["createShellToolDefinition"], {
  createLocalBashOperations: () => ops,
  resolveSpawnContext,
  DEFAULT_MAX_LINES: 1,
  DEFAULT_MAX_BYTES: 1024,
  createShellRenderers: () => ({}),
  bashSchema: {},
  bashOutputSchema: {},
  OutputAccumulator: class {
    finish() {}
    closeTempFile() {}
    snapshot() {
      return { content: "", truncation: { truncated: false } };
    }
  },
});
const l = JSON.stringify,
  opt = (s) => (s == null ? "none" : "(some " + l(s) + ")");
const pairs = (items) =>
  "[" + items.map(([a, b]) => "(" + l(a) + "," + l(b) + ")").join(",") + "]";
const envTerm = (e) => "(fromEntries " + pairs(Object.entries(e)) + ")";
const leanSession = (s) =>
  s
    ? "(some ⟨" +
      [
        l(s.id),
        l(s.file),
        s.model ? "(some (" + s.model.map(l).join(",") + "))" : "none",
        l(s.thinking),
      ].join(",") +
      "⟩)"
    : "none";
const code = ["import PiChildEnv", "open HarnessSecurity.PiChildEnv"];
const stale = {
  PI_SESSION_ID: "old-id",
  PI_SESSION_FILE: "old-file",
  PI_MODEL: "old-model",
  PI_PROVIDER: "old-provider",
  PI_REASONING_LEVEL: "old-level",
};
const pathFixtures = [
  {},
  { PATH: "" },
  { Path: "/x:/fixture/bin", PATH: "/two" },
  { pAtH: ":/x::", Path: "", PI_BASH_COMMAND: "old-command" },
];
const contexts = [
  null,
  { id: "id", file: "", model: null, thinking: "" },
  { id: "会话", file: "/s", model: ["p", "m"], thinking: "high" },
];
let childChecks = 0,
  launchCount = 0;
function childProbe(env) {
  const keys = Object.keys(env);
  const program =
    "const keys=JSON.parse(process.argv[1]);process.stdout.write(JSON.stringify([Object.hasOwn(process.env,'OSC7577_TOKEN'),keys.map(k=>process.env[k])]));";
  const child = spawnSync(
    process.execPath,
    ["-e", program, JSON.stringify(keys)],
    { env, encoding: "utf8", timeout: 10000 },
  );
  assert.equal(child.status, 0, child.stderr);
  assert.deepEqual(JSON.parse(child.stdout), [false, keys.map((k) => env[k])]);
  childChecks++;
}
async function scenario(record, secret, pathIndex) {
  const original = {
    ...record,
    ...(secret === undefined ? {} : { [key]: secret }),
    FIXTURE: "kept",
    ...stale,
  };
  proc.env = { ...original };
  claims = [];
  const priorDispatches = dispatches;
  const offline = pathIndex % 2 === 0;
  await main(offline ? ["--offline"] : []);
  assert.equal(dispatches, priorDispatches + 1);
  code.push(
    "#guard (takeToken " + envTerm(original) + ").1 == " + opt(claims[0]),
  );
  assert.equal(claims.length, 1);
  code.push(
    "#guard entries (startupEnv " +
      envTerm(original) +
      " " +
      offline +
      ") == " +
      pairs(Object.entries(proc.env)),
  );
  const events = [],
    observed = [];
  for (const [index, ctx] of contexts.entries()) {
    const ext = ctx && {
      cwd: "/fixture",
      model: ctx.model && { provider: ctx.model[0], id: ctx.model[1] },
      sessionManager: {
        getSessionId: () => ctx.id,
        getSessionFile: () => ctx.file,
      },
      thinkingLevel: ctx.thinking,
    };
    proc.env.FIXTURE = "step" + index;
    events.push('.set "FIXTURE" ' + l(proc.env.FIXTURE));
    for (const mode of ["argv", "env", "stdin"]) {
      transport = mode;
      for (const tool of [false, true]) {
        const expose = (pathIndex + index) % 2 === 0;
        const cmd = "fixture-text-" + index;
        launchOptions = undefined;
        if (tool) {
          const def = createShellToolDefinition(
            "/fixture",
            { name: "bash", shellName: "bash" },
            expose ? undefined : { exposeSessionEnvironment: false },
          );
          await assert.rejects(
            def.execute("fixture", { command: cmd }, undefined, undefined, ext),
            (e) => e === boundary,
          );
        } else {
          await assert.rejects(
            ops.exec(cmd, "/fixture", { onData() {} }),
            (e) => e === boundary,
          );
        }
        assert.ok(launchOptions);
        assert.ok(!Object.hasOwn(launchOptions.env, key));
        assert.deepEqual(
          launchOptions.args,
          mode === "argv" ? ["-c", cmd] : ["-c"],
        );
        if (secret === "synthetic" && index === 1 && mode === "argv")
          childProbe(launchOptions.env);
        observed.push(pairs(Object.entries(launchOptions.env)));
        const launch =
          "⟨" +
          [l(bin), tool, expose, leanSession(ctx), l(mode), l(cmd)].join(",") +
          "⟩";
        events.push(".launch " + launch);
        launchCount++;
      }
    }
    delete proc.env.PI_PROVIDER;
    events.push('.unset "PI_PROVIDER"');
    assert.equal(takeProgramResumeToken(), undefined);
    events.push(".take");
  }
  code.push(
    "#guard (observe (startupEnv " +
      envTerm(original) +
      " " +
      offline +
      ") [" +
      events.join(",") +
      "]).map entries == [" +
      observed.join(",") +
      "]",
  );
}
// This worker receives only the synthetic environment supplied by its parent.
// The original editor spawner inherits it a second time, without an env override.
async function editorWorker() {
  const actualTake = get("tui/src/program-resume", [
    "PROGRAM_RESUME_TOKEN_ENV",
    "takeProgramResumeToken",
  ]).takeProgramResumeToken;
  const probe =
    "const fs=require('node:fs');const f=process.argv[1];const keys=JSON.parse(fs.readFileSync(f,'utf8'));fs.writeFileSync(f,JSON.stringify([Object.hasOwn(process.env,'OSC7577_TOKEN'),keys.map(k=>[k,process.env[k]])]));";
  const { editInExternalEditor } = get(
    src + "modes/interactive/external-editor",
    ["editInExternalEditor"],
    {
      ...fs,
      join: path.join,
      tmpdir: () => out,
      stripBom: (s) => s,
      process: { platform: process.platform, stdout: { write() {} } },
      spawn: (editor, args, options) => {
        assert.equal(editor, "fixture-editor");
        assert.ok(!Object.hasOwn(options, "env"));
        return require("node:child_process").spawn(
          process.execPath,
          ["-e", probe, ...args],
          options,
        );
      },
    },
  );
  const captured = actualTake();
  const keys = JSON.parse(process.argv[6]);
  const result = await editInExternalEditor({
    command: "fixture-editor",
    content: JSON.stringify(keys),
  });
  assert.equal(result.status, "complete", result.message);
  process.stdout.write(
    JSON.stringify([captured ?? null, ...JSON.parse(result.content)]),
  );
}
function editorCase(original) {
  const keys = Object.keys(original).filter((k) => k !== key);
  const result = spawnSync(
    process.execPath,
    [__filename, compiler, root, out, "--editor", JSON.stringify(keys)],
    { env: original, encoding: "utf8", timeout: 30000 },
  );
  assert.equal(result.status, 0, result.stderr);
  const [claimed, hasToken, seen] = JSON.parse(result.stdout);
  assert.equal(hasToken, false);
  assert.deepEqual(
    seen,
    keys.map((k) => [k, original[k]]),
  );
  code.push(
    "#guard (takeToken " + envTerm(original) + ").1 == " + opt(claimed),
  );
  code.push(
    "#guard (observe (takeToken " +
      envTerm(original) +
      ").2 [.externalEditor]).map entries == [" +
      pairs(seen) +
      "]",
  );
}

(async () => {
  if (process.argv[5] === "--editor") return editorWorker();
  for (const value of [undefined, "", "synthetic", "替换值"])
    editorCase({
      FIXTURE: "public",
      ...(value === undefined ? {} : { [key]: value }),
      PI_SESSION_ID: "parent",
    });
  for (const [i, rec] of pathFixtures.entries())
    for (const secret of [undefined, "", "synthetic", "替换值"])
      await scenario(rec, secret, i);
  fs.writeFileSync(
    path.join(out, "PiChildEnvObservations.lean"),
    code.join("\n") + "\n",
  );
  console.log(
    dispatches +
      " startup histories, " +
      launchCount +
      " spawn environments and " +
      childChecks +
      " local shell-environment probes and 4 real inherited editor launches",
  );
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
