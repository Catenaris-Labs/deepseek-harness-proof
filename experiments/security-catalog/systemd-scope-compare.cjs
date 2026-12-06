const fs = require("node:fs"), path = require("node:path"), os = require("node:os");
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const { declarations, file, load, methods } = require("./source-fixture.cjs")(compiler, dsh);
const source = n => file("subprocess/subprocess-local/src/" + n + ".ts");
const tree = source("linux-scope");
const ownerClass = load("function make(existsSync, managerEnvironment, cleanupLinuxLaunchFiles) {\n" +
  declarations(tree, ["MISSING_UNIT", "SYSTEMCTL_TIMEOUT_MS", "SCOPE_INITIAL_POLL_INTERVAL_MS",
    "KILL_ALL_MEMBERS", "SystemdScopeOwner"]) + "\nreturn SystemdScopeOwner; }", "make");
const proto = source("runner-protocol");
const files = load(declarations(proto, ["removeLinuxLaunchFiles", "cleanupLinuxLaunchFiles",
  "createLinuxLaunchFiles", "readLinuxStartupError"]), "({createLinuxLaunchFiles,cleanupLinuxLaunchFiles,readLinuxStartupError})",
  { ...fs, tmpdir: os.tmpdir, join: path.join });
const waitWithAbort = load(declarations(source("managed-owner"), ["waitWithAbort"]), "waitWithAbort");
const bind = load(declarations(source("spawn"), ["bindManagedProcess"]), "bindManagedProcess", {
  waitWithAbort, prepareManagedProcessBinding: () => ({}),
});

function register(launch, spec) {
  const Service = methods(source("index"), ["spawn", "watchLinuxScopeStart"], {
    validateSubprocessSpec() {}, targetEnvironment: () => ({}), launchLinuxScope: launch,
    bindManagedProcess: bind, prepareManagedProcessBinding: () => ({}),
  });
  const service = Object.assign(new Service(), { live: new Set(), selectContainmentMode: () => "linux-scope",
    linuxScopeDecision: { literalArgv: [], generation: 1 } });
  return { service, handle: service.spawn(spec) };
}
const spec = { argv: ["fixture"], cwd: process.cwd(), graceMs: 10,
  stdio: { stdin: "ignore", stdout: "inherit", stderr: "inherit" } };
const checks = ["import SystemdScope", "open HarnessSecurity.SystemdScope HarnessSecurity.ProcessExit"];
const guard = e => checks.push("#guard " + e);
const flush = () => new Promise(resolve => setImmediate(resolve));
const textResult = stdout => ({ status: 0, stdout, stderr: "" });
const unit = (active, tasks = "1", load = "loaded") =>
  "LoadState=" + load + "\nActiveState=" + active + (tasks === null ? "" : "\nTasksCurrent=" + tasks);
const absent = { status: 1, stdout: "", stderr: "Unit scope-test.scope could not be found." };
const bad = { status: 1, stdout: "", stderr: "user manager unavailable" };
const raw = value => "(parsed " + JSON.stringify(value) + ")";
const literal = (reply, config) => "{ reply := " + reply + Object.entries(config)
  .map(([k, v]) => ", " + k + " := " + v).join("") + " : Read }";

let pollCases = 0;
async function sample(result, config = {}, prior = false) {
  // Distinct reads of requestPath can disagree. Throw on unexpected paths.
  let phase = "entry", absentRead = 0, inAbsent = false;
  const Owner = ownerClass(p => {
    assert.equal(p, "test.request");
    if (phase === "entry") return !config.consumedAtEntry;
    if (inAbsent && !absentRead++) return !config.consumedAtAbsentCheck;
    return config.requestExists ?? true;
  }, () => ({}));
  let scope, stoppedEmpty = false, requery = false, missing = false;
  const direct = { running: () => (phase === "entry" ? config.directAtEntry : config.runningNow) ?? true };
  scope = new Owner("scope-test.scope", { files: { requestPath: "test.request" } }, direct, "systemctl",
    (_cmd, args) => { assert.deepEqual(args, ["--user", "stop", "scope-test.scope"]); stoppedEmpty = true; },
    async (cmd, args) => {
      assert.equal(cmd, "systemctl");
      assert.deepEqual(args, ["--user", "show", "scope-test.scope", "--property=LoadState",
        "--property=ActiveState", "--property=TasksCurrent"]);
      phase = "reply";
      if (config.stale) scope.wakeObservation();
      if (config.consumedBySignal) scope.establishment = "established";
      if (result instanceof Error) throw result;
      return result;
    }, assert.fail);
  scope.establishment = prior ? "established" : "pending";
  scope.terminationRequested = config.terminationRequested ?? false;
  if (config.killFailed) scope.killFailure = Error("signal failed");
  if (config.directBarrier) scope.directKillSettlement = Promise.resolve();
  const absentUnit = scope.absentUnit.bind(scope);
  scope.absentUnit = () => { missing = true; inAbsent = true; return absentUnit(); };
  // Record the recursive invocation independently of its subsequent query.
  const rangeActive = scope.rangeActive.bind(scope);
  scope.rangeActive = async () => { requery = true; return true; };
  let label;
  try {
    const active = await rangeActive();
    label = requery ? "requeryAfterDirect" : active ? "poll" : stoppedEmpty ? "releaseEmpty"
      : missing ? "stopMissing" : "stopTerminal";
  } catch (err) {
    if (err.code === "ERR_ASSERTION") throw err;
    label = "error";
  }
  const reply = result instanceof Error ? ".queryRejected" : result.status === 0 ? raw(result.stdout)
    : result === absent ? ".missing" : ".unreadable";
  const read = literal(reply, config);
  guard("(decision " + prior + " " + read + ", establishedAfter " + prior + " " + read + ") == " +
    "(." + label + ", " + (scope.establishment === "established") + ")");
  pollCases++;
}

async function samples() {
  const flags = [false, true];
  for (const active of ["active", "activating", "reloading", "deactivating", "inactive", "failed", "unknown"]) {
    for (const count of [null, "[not set]", "0", "000", "1", "1".repeat(310)]) {
      await sample(textResult(unit(active, count)), { terminationRequested: true, runningNow: false });
    }
  }
  for (const rawState of ["", "garbled", "=a", unit("active") + "\nLoadState=loaded",
    unit("active", "bad"), unit("active", "-1"), unit("active", "１２"), unit("active", ""),
    unit("active", "0") + "\r", unit("active", "0") + "\nUnexpected=0",
    "LoadState=loaded\nfoo=1", "TasksCurrent=0\r\n\r\nActiveState=active\r\nLoadState=loaded",
    "ActiveState=unknown=value\nLoadState=loaded", unit("active", null, "unloaded")]) {
    await sample(textResult(rawState), { terminationRequested: true, runningNow: false });
  }
  for (const prior of flags) for (const runningNow of flags) for (const requestExists of flags)
    for (const consumedAtAbsentCheck of flags) for (const killFailed of flags) {
      for (const reply of [absent, textResult(unit("inactive", null, "not-found"))])
        await sample(reply, { runningNow, requestExists, consumedAtAbsentCheck, killFailed }, prior);
    }
  for (const requested of flags) for (const zero of flags) for (const runningNow of flags)
    for (const requestExists of flags) for (const killFailed of flags)
      for (const directAtEntry of flags) for (const directBarrier of flags)
        await sample(textResult(unit("active", zero ? "0" : "3")), { terminationRequested: requested,
          runningNow, requestExists, killFailed, directAtEntry, directBarrier });
  for (const stale of flags) for (const consumedAtEntry of flags) for (const result of
    [new Error("query rejected"), bad, absent, textResult("malformed"), textResult(unit("failed"))]) {
    await sample(result, { stale, consumedAtEntry, consumedBySignal: stale });
  }
}

// Keep the real owner, binding and registry callbacks. The manager query,
// direct process and timer are controlled; request consumption uses a real file.
async function registry(dir, variant) {
  const directory = path.join(dir, variant);
  fs.mkdirSync(directory);
  const requestPath = path.join(directory, "launch-request.json");
  fs.writeFileSync(requestPath, "launch");
  const direct = Promise.withResolvers(), questions = [], sleeps = [], trace = [];
  const Owner = ownerClass(fs.existsSync, () => ({}), files.cleanupLinuxLaunchFiles);
  let running = true, released = 0;
  const owner = new Owner("scope-test.scope", { files: { directory, requestPath, startupErrorPath: path.join(directory, "startup-error.json") }, terminationSignals: new Set() },
    { running: () => running, signal: () => true, settled: direct.promise }, "systemctl",
    (_cmd, args) => {
      if (args[1] === "stop") { released++; return { status: 0 }; }
      assert.equal(args[1], "kill");
      return variant === "barrier" ? bad : { status: 0 };
    }, () => { const q = Promise.withResolvers(); questions.push(q); return q.promise; },
    () => { const s = Promise.withResolvers(); sleeps.push(s); return s.promise; });
  const { service, handle } = register(() => ({ direct: direct.promise,
    stdin: null, stdout: null, stderr: null, owner }), spec);
  const check = () => guard("((run true {} ((annotate false [" + trace.join(", ") +
    "]).filterMap bindingEvent)).release == .removed) == " + !service.live.has(handle));
  const settle = async () => {
    running = false; direct.resolve({ exitCode: 0, signal: null });
    trace.push("(.host .directOK)"); await flush(); check();
  };
  const answer = async (result, config) => {
    assert.equal(questions.length, 1);
    const packet = result.status === 0 ? "(.stdout " + JSON.stringify(result.stdout) + ")"
      : "(.nonzero " + (result === absent) + ")";
    const facts = "{ " + Object.entries(config).map(([key, v]) => key + " := " + v).join(", ") + " }";
    trace.push("(.read " + packet + " " + facts + ")");
    questions.shift().resolve(result); await flush(); check();
  };
  if (variant === "barrier") owner.signal("SIGKILL");
  trace.push("(.host .wait)");
  let observed = "pending";
  handle.waitForExit().then(v => { observed = v ? "confirmed" : "cancelled"; }, () => { observed = "error"; });
  if (variant === "beforeStart") {
    await answer(absent, {});
    assert.equal(sleeps.length, 1); await settle(); sleeps.shift().resolve(); await flush();
    await answer(absent, { runningNow: false, directAtEntry: false });
  } else if (variant === "stale") {
    fs.unlinkSync(requestPath);
    owner.signal("SIGTERM");
    trace.push("(.signalCheck true)");
    await answer(textResult(unit("inactive")), {
      stale: true, consumedBySignal: true, terminationRequested: true, requestExists: false });
    assert.equal(observed, "pending");
    await answer(textResult(unit("active", "0")), {
      terminationRequested: true, requestExists: false });
    assert.equal(released, 1); await settle();
  } else if (variant === "barrier") {
    await answer(textResult(unit("active")), {
      terminationRequested: true, killFailed: true, directBarrier: true });
    assert.equal(observed, "pending"); assert.equal(questions.length, 0);
    await settle();
    await answer(textResult(unit("inactive")), {
      runningNow: false, directAtEntry: false, terminationRequested: true, killFailed: true });
  } else {
    await settle();
    await answer(bad, { runningNow: false });
    assert.equal(observed, "error"); assert.equal(service.live.size, 1); return;
  }
  assert.equal(service.live.size, 0);
  assert.equal(observed, "confirmed");
}

async function launchThroughService() {
  const Owner = ownerClass(fs.existsSync, () => ({}), files.cleanupLinuxLaunchFiles);
  const child = Object.assign(new (require("node:events").EventEmitter)(),
    { pid: 1, exitCode: null, signalCode: null, stdin: null, stdout: null, stderr: null });
  // All process and systemctl operations are local fixtures. Use the stock
  // launch-files writer, startup outcome reader, unit stem, argument builder,
  // owner, binder, registry and cleanup; never send a process signal.
  let launchFiles, option, queryUnit;
  const reply = Promise.withResolvers();
  const launch = load(declarations(tree, ["unitStem", "scopeArgs", "LinuxScopeNotStartedError",
    "LinuxScopeStartup", "directOutcome", "launchLinuxScope"]), "launchLinuxScope", {
    SystemdScopeOwner: Owner, existsSync: fs.existsSync, randomBytes: require("node:crypto").randomBytes,
    ...files, createLinuxLaunchFiles(request) { launchFiles = files.createLinuxLaunchFiles(request); return launchFiles; },
    runnerStdio: () => ["ignore", "inherit", "inherit"], runnerEnvironment: () => ({}),
    controlPipe: () => undefined, signalChildGroup: assert.fail,
  });
  try {
    const { service, handle } = register((s, env, literalArgv) => launch(s, env, literalArgv, {
      runnerInvocation: ["fixture-runner"], spawn(_cmd, args) {
        option = args.find(arg => arg.startsWith("--unit=")); return child;
      }, spawnSync: assert.fail, systemctlQuery(_cmd, args) { queryUnit = args[2]; return reply.promise; },
      sleep: assert.fail,
    }), spec);
    const payload = JSON.parse(fs.readFileSync(launchFiles.requestPath, "utf8"));
    assert.equal(payload.cwd, spec.cwd);
    const wait = handle.waitForExit();
    fs.unlinkSync(launchFiles.requestPath);
    child.exitCode = 0; child.emit("exit", 0, null);
    assert.deepEqual(await handle.done, { exitCode: 0, signal: null });
    assert.equal(service.live.has(handle), true);
    const stem = option.slice("--unit=".length);
    assert.equal(queryUnit, stem + ".scope");
    guard("Pure.scopeLaunchArg " + JSON.stringify(stem) + " == " + JSON.stringify(option));
    guard("Pure.scopeObservedUnit " + JSON.stringify(stem) + " == " + JSON.stringify(queryUnit));
    const text = unit("inactive");
    reply.resolve(textResult(text));
    assert.equal(await wait, true); await flush();
    assert.equal(service.live.size, 0); assert.equal(fs.existsSync(launchFiles.directory), false);
    guard("((run true {} ((annotate false [.host .wait, .host .directOK, .read (.stdout " +
      JSON.stringify(text) + ") { runningNow := false }]).filterMap bindingEvent)).release == .removed) == " +
      !service.live.has(handle));
  } finally {
    if (launchFiles) files.cleanupLinuxLaunchFiles(launchFiles);
  }
}


async function main() {
  await launchThroughService();
  await samples();
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "dsh-scope-state-"));
  try { for (const v of ["beforeStart", "stale", "barrier", "error"]) await registry(dir, v); }
  finally { fs.rmSync(dir, { recursive: true, force: true }); }
  fs.writeFileSync(path.join(out, "SystemdScopeObservations.lean"), checks.join("\n") + "\n");
  console.log("DSH systemd scope: " + pollCases + " manager queries, 5 registry histories, " +
    checks.filter(s => s.startsWith("#guard")).length + " Lean comparisons");
}
main().catch(e => { console.error(e); process.exitCode = 1; });
