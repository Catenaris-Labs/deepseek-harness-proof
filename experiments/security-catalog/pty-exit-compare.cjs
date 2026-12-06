const assert = require("node:assert/strict");
const fs = require("node:fs"), path = require("node:path"), { PassThrough } = require("node:stream");
const [compiler, dsh, out] = process.argv.slice(2);
const { file, declarations, methods, load } = require("./source-fixture.cjs")(compiler, dsh);
const provider = file("subprocess/subprocess-local/src/terminal.ts");
const serviceTree = file("subprocess/subprocess-local/src/index.ts");
const controllerTree = file("api/terminal-controller/src/terminal.ts");
const records = new Set();
const guard = s => records.add("#guard " + s);
const flush = () => new Promise(resolve => setImmediate(resolve));
const root = { pid: 17, started: "original" }, child = { pid: 24, started: "first" };
const list = xs => "[" + xs.join(", ") + "]";
const leanMember = m => "⟨" + m.pid + ", " + JSON.stringify(m.started) + "⟩";
const memberList = xs => list(xs.map(leanMember));
const snap = s => "⟨" + [s.tree, s.session, s.alive].map(memberList).join(", ") + "⟩";
const same = (x, y) => x.pid === y.pid && x.started === y.started;
const waitState = (name, p) => {
  const result = { state: "pending", name };
  p.then(v => { result.state = "ok"; result.value = v; }, e => { result.state = "error"; result.error = e; });
  return result;
};
function snapshot(s) {
  return { complete: true, tree: () => s.tree, session: () => s.session,
    alive: m => s.alive.some(x => same(x, m)) };
}
const makeHandle = load("function make(delay, raceWithDelay, Date) {" +
  declarations(provider, ["signalName", "LocalTerminalHandle"]).replace("export class", "class") + ";return LocalTerminalHandle;}", "make",
  { PassThrough, constants: require("node:os").constants });
const spec = { argv: ["fixture-shell"], cwd: process.cwd(), graceMs: 1, rows: 24, cols: 80, terminalType: "xterm" };
async function fixture(options = {}) {
  const state = { table: { tree: [root], session: [], alive: [root] }, signals: [], reads: 0,
    snapshotError: false, closeFault: false, activityFault: false, activityDisposes: 0, ticks: [] };
  const pty = { pid: root.pid, resume() {}, pause() {},
    onData(f) { this.data = f; return { dispose() { if (state.closeFault) throw Error("listener dispose"); } }; },
    onExit(f) { this.callback = f; return { dispose() {} }; },
    kill(sig) { state.signals.push(sig ?? "bare"); options.kill?.(this, state); },
    exit(code = 0, signal = 0) { this.callback({ exitCode: code, signal }); },
  };
  const inspector = { snapshot() { if (state.snapshotError) throw Error("scan unavailable"); return snapshot(state.table); },
    isAlive(m) { return snapshot(state.table).alive(m); },
    signalProcess(m, sig) { state.signals.push([m, sig]); options.signal?.(m, sig, state); } };
  if (options.noRoot) state.table = { tree: [], session: [], alive: [] };
  let now = 0;
  const Handle = makeHandle(() => Promise.resolve(), options.race ?? ((p, _ms, timeout) => {
    // The original race is exercised with the real timer in nativeScope().
    return timeout === undefined ? Promise.resolve() : p;
  }), { now: () => now += 5 });
  const Service = methods(serviceTree, ["spawnTerminal", "watchLinuxScopeStart", "disposeManagedProcesses"], {
    targetEnvironment: () => ({}), LocalTerminalHandle: Handle, loadNodePty: () => ({ spawn: () => pty }),
    prepareShellActivity: (_spec, env) => options.monitor ? { env, argv: spec.argv, inspect: () => ({ state: "unknown", revision: 0 }),
      dispose() { state.activityDisposes++; if (state.activityFault) throw Error("activity dispose"); } } : undefined,
    prepareLinuxTerminalScope: () => ({ bindOwner: () => options.owner,
      resolveOutcome: value => { if (options.outcomeFault) throw Error("bootstrap result"); return value; } }),
  });
  const service = Object.assign(new Service(), { terminalInspector: inspector,
    internals: { platform: options.platform ?? "linux" }, terminals: new Set(), live: new Set(), controlChannels: new Set(),
    selectContainmentMode: () => options.owner ? "linux-scope" : "fallback",
    linuxScopeDecision: { literalArgv: [], generation: 1 }, watchLinuxScopeStart() {},
    terminateForHostExit() { for (const h of this.terminals) h.terminateForHostExit(); },
  });
  const handle = await service.spawnTerminal({ ...spec, shellActivity: !!options.monitor });
  const done = waitState("done", handle.done);
  return { state, service, handle, pty, done };
}

function memberChecks() {
  const rootAlias = { pid: 17, started: "later" }, stranger = { pid: 24, started: "second" };
  const newcomer = { pid: 64, started: "new" };
  const scans = [
    { tree: [root, child], session: [root, child, newcomer], alive: [root, child, newcomer] },
    { tree: [rootAlias, stranger], session: [stranger, newcomer], alive: [rootAlias, stranger, newcomer] },
    { tree: [], session: [child], alive: [child] },
    { tree: [root, stranger], session: [], alive: [root, stranger] },
  ];
  // Repeated and interleaved snapshots include process identities with reused
  // numeric PIDs and members appearing in both the tree and session.
  return Promise.all([false, true].map(async noRoot => {
    const f = await fixture({ noRoot, monitor: true });
    const history = [];
    for (const s of [...scans, ...scans.slice().reverse()]) {
      history.push(snap(s)); f.state.table = s;
      const got = f.handle.descendants(snapshot(s));
      guard(list(history) + ".foldl (descendants 17 " + (noRoot ? "none" : '(some "original")') +
        ") [] == " + memberList(got));
    }
  }));
}

const managed = (first, later, exited, term = "ok", kill = "ok", race = "ok") =>
  "(.managed ." + term + " ." + first + " ." + kill + " ." + later + " ." + race + " " + exited + ")";
const fallback = (pre, post, ops, windows, exited, identity, alive) =>
  "(.fallback " + pre + " " + post + " ." + ops + " " + [windows, exited, identity, alive].join(" ") + ")";
const clear = "(.observed [])", survivor = "(.observed " + memberList([child]) + ")";
const attempt = (b, listeners = "ok", activity = "ok") => "⟨" + b + ", ." + listeners + ", ." + activity + "⟩";
const phase = async (f, monitor, history) => {
  await flush();
  const membership = f.service.terminals.has(f.handle);
  guard("(" + list(history) + ".foldl (step " + monitor + ") .available == .removed) == " + !membership);
};
async function managedChecks() {
  let count = 0;
  for (const first of ["waiting", "stopped", "failed", "timeout"])
    for (const later of ["ok", "error", "pending"]) for (const exited of [false, true]) {
      const original = Promise.withResolvers(), fresh = Promise.withResolvers();
      let reads = 0;
      const calls = [];
      const owner = { waitForExit() { return ++reads === 1 ? original.promise : fresh.promise; },
        signal(s) { calls.push(s); }, terminateForHostExit() {}, cleanup() {} };
      const f = await fixture({ owner, race: (p, _ms, timeout) => timeout && first === "timeout" ? Promise.resolve(timeout)
        : timeout === undefined ? Promise.resolve() : p });
      const closing = waitState("terminate", f.handle.terminate());
      assert.equal(calls.length, 1);
      if (exited) f.pty.exit(5);
      if (first === "stopped") original.resolve();
      if (first === "failed") original.reject(Error("initial observation"));
      await flush();
      if (first === "timeout" || first === "failed") {
        const next = first === "failed" ? fresh : original;
        if (later === "ok") next.resolve();
        if (later === "error") next.reject(Error("late observation"));
      }
      await flush();
      const b = managed(first, later, exited);
      guard("physical " + b + " == ." + closing.state);
      await phase(f, false, [".terminate", ".attempt " + attempt(b)]);
      assert.equal(reads, first === "failed" ? 2 : 1);
      assert.deepEqual(calls, first === "timeout" || first === "failed" ? ["SIGTERM", "SIGKILL"] : ["SIGTERM"]);
      if (first === "failed" && later === "ok") assert.equal(closing.error.message, "initial observation");
      if (first === "failed" && later === "error") assert.deepEqual(closing.error.errors.map(x => x.message),
        ["initial observation", "late observation"]);
      count++;
    }
  return count;
}

async function fallbackChecks() {
  let count = 0;
  for (const variant of ["exit", "before", "after", "noEvent", "fault", "windowsGone", "windowsNoRoot", "rootRecheck"]) {
    const windows = variant.startsWith("windows") || variant === "rootRecheck";
    const f = await fixture({ monitor: true, platform: windows ? "win32" : "darwin", noRoot: variant === "windowsNoRoot",
      kill(pty, s) {
        if (variant === "noEvent") return;
        if (variant === "after") s.table = { tree: [root, child], session: [], alive: [root, child] };
        pty.exit();
      }, signal(m, _s, state) { if (m.pid === 17) state.table = { tree: [], session: [], alive: [] }; } });
    if (variant === "before") f.state.table = { tree: [root, child], session: [], alive: [root, child] };
    if (variant === "fault") f.state.snapshotError = true;
    if (variant === "rootRecheck") {
      // The final shellGone read and the later synthetic-exit recheck are independent.
      let reads = 0; f.handle.inspector.isAlive = () => ++reads >= 5;
    }
    const promise = f.handle.terminate();
    assert.equal(promise, f.handle.terminate());
    const result = waitState("fallback close", promise);
    await flush();
    const pre = variant === "before" ? survivor : variant === "fault" ? ".fault" : clear;
    const post = variant === "after" ? survivor : clear;
    const exited = ["exit", "after", "windowsNoRoot"].includes(variant);
    const b = fallback(pre, post, "ok", windows, exited, !f.handle.rootIdentity ? false : true,
      !["windowsGone", "rootRecheck"].includes(variant));
    guard("physical " + b + " == ." + result.state);
    await phase(f, true, [".terminate", ".attempt " + attempt(b)]);
    if (variant === "windowsGone") assert.deepEqual(f.done.value, { exitCode: null, signal: null });
    if (variant === "rootRecheck") assert.equal(f.done.state, "pending");
    if (variant === "noEvent" || variant === "before" || variant === "after" || variant === "fault")
      assert.equal(result.state, "error");
    count++;
  }
  return count;
}

async function retryChecks() {
  const f = await fixture({ monitor: true });
  f.pty.exit(); await phase(f, true, [".topExit"]);
  assert.equal(f.service.terminals.has(f.handle), true);
  const b = fallback(clear, clear, "ok", false, true, true, true);
  const history = [".topExit"];
  f.state.closeFault = true;
  await f.handle.terminate().then(assert.fail, () => {});
  history.push(".terminate", ".attempt " + attempt(b, "error"));
  await phase(f, true, history);
  f.state.closeFault = false; f.state.activityFault = true;
  await f.handle.terminate().then(assert.fail, () => {});
  history.push(".terminate", ".attempt " + attempt(b, "ok", "error"));
  await phase(f, true, history);
  assert.equal(f.handle.quiescent, true); assert.equal(f.service.terminals.size, 1);
  f.state.activityFault = false;
  await f.service.disposeManagedProcesses();
  history.push(".terminate", ".attempt " + attempt(b));
  await phase(f, true, history); assert.equal(f.service.terminals.size, 0);
}

async function nativeScope() {
  const q = Promise.withResolvers(), src = file("subprocess/subprocess-local/src/linux-scope.ts");
  const vars = ["MISSING_UNIT", "KILL_ALL_MEMBERS", "SYSTEMCTL_TIMEOUT_MS", "SCOPE_INITIAL_POLL_INTERVAL_MS",
    "SystemdScopeOwner"];
  const Owner = load(declarations(src, vars), "SystemdScopeOwner",
    { existsSync: () => false, managerEnvironment: () => ({}), cleanupLinuxLaunchFiles() {} });
  const calls = [], queries = [];
  const owner = new Owner("fixture.scope", { files: { requestPath: "fixture" }, terminationSignals: new Set() },
    { running: () => false, settled: Promise.resolve(), signal() { assert.fail(); } }, "systemctl",
    (_cmd, args) => { calls.push(args[1]); return { status: 0 }; },
    async (_cmd, args) => {
      assert.equal(args[2], "fixture.scope");
      const gen = owner.wakeGeneration, result = await q.promise;
      queries.push({ raw: result.stdout, stale: gen !== owner.wakeGeneration, requested: owner.terminationRequested });
      return result;
    }, assert.fail);
  const realRace = load(declarations(provider, ["delay", "raceWithDelay"]), "raceWithDelay");
  const f = await fixture({ owner, race: realRace });
  const p = f.handle.terminate();
  await new Promise(resolve => setTimeout(resolve, 8)); // leave the original observation pending past grace
  assert.equal(f.service.terminals.size, 1); assert.deepEqual(calls, ["kill", "kill"]);
  f.pty.exit();
  const raw = "ActiveState=active\nTasksCurrent=0\nLoadState=loaded";
  q.resolve({ status: 0, stdout: raw, stderr: "" }); await p;
  assert.deepEqual(calls, ["kill", "kill", "stop"]);
  assert.equal(f.service.terminals.size, 0);
  // The second signal invalidated the first read; the owner queried again.
  assert.equal(queries.length, 2);
  const history = list(queries.map(x => "(.read (.stdout " + JSON.stringify(x.raw) + ") " +
    "{ stale := " + x.stale + ", consumedAtEntry := true, runningNow := false, directAtEntry := false, " +
    "terminationRequested := " + x.requested + " })"));
  guard("scopeOutcome (HarnessSecurity.SystemdScope.annotate false " + history + ") == .ok");
  guard("receipt " + attempt(managed("timeout", "ok", true)) + " == .ok");
}

async function webChecks() {
  const retention = file("api/terminal-controller/src/retention.ts");
  const TerminalRetention = load(declarations(retention, ["TerminalRetention"]), "TerminalRetention");
  const Browser = load(declarations(controllerTree, ["BrowserTerminal"]), "BrowserTerminal", {
    TerminalRetention, requireHeadless: () => ({ Terminal: class { loadAddon() {} write(_s, cb) { cb(); } dispose() {} } }),
    requireSerialize: () => ({ SerializeAddon: class {} }),
  });
  const f = await fixture({ monitor: true, kill(pty) { pty.exit(4); } });
  const release = Promise.withResolvers();
  const browser = new Browser(f.handle, { state: "running", cols: 80, rows: 24 }, 10, 1024, () => release.promise);
  const ownerEvents = [];
  browser.monitor({ unattendedTimeoutMs: 0, activityPollIntervalMs: 100, cleanupRetryMs: 1000 },
    () => ownerEvents.push("closing"), () => ownerEvents.push("closed"), assert.fail);
  function checkDisplay(info, source) {
    const direct = info.state === "running" ? ".waiting" : info.state === "failed" ? ".failed" :
      info.exitCode === null ? "(.exited none)" : "(.exited (some " + info.exitCode + "))";
    guard("display " + source + " == " + direct);
  }
  checkDisplay(browser.info, ".pending .waiting");
  f.pty.data("output"); const closing = waitState("web close", browser.close()); await flush();
  assert.equal(browser.info.state, "exited"); assert.equal(browser.info.exitCode, 4);
  assert.equal(f.service.terminals.size, 0); assert.equal(browser.screenReleased, false);
  const a = attempt(fallback(clear, clear, "ok", false, true, true, true));
  const check = status => guard("webClose " + a + " .ok ." + status + " .ok .ok == ." + closing.state);
  checkDisplay(browser.info, ".ok (topResult 4 false true)");
  assert.deepEqual(ownerEvents, ["closing"]);
  check("pending"); release.resolve(); await flush(); check("ok"); assert.equal(browser.screenReleased, true);
  assert.deepEqual(ownerEvents, ["closing", "closed"]);
  await browser.dispose();

  for (const variant of ["signal", "captureError", "bootstrapError"]) {
    const source = await fixture({ monitor: true, owner: variant === "bootstrapError" ? {
      signal() {}, waitForExit: () => Promise.resolve(),
    } : undefined, outcomeFault: variant === "bootstrapError" });
    const view = new Browser(source.handle, { state: "running", cols: 80, rows: 24 }, 10, 1024);
    if (variant === "captureError") source.handle.output.destroy(Error("read failed"));
    else source.pty.exit(31, variant === "signal" ? 999 : 0);
    await view.drained;
    assert.equal(view.info.state, variant === "signal" ? "exited" : "failed");
    checkDisplay(view.info, variant === "signal" ? ".ok (topResult 31 false false)" :
      variant === "captureError" ? ".error .waiting" : ".ok .failed");
    assert.ok(source.service.terminals.has(source.handle));
    if (variant === "captureError") source.pty.exit();
    await view.close();
  }
}
async function macTerminal(packageRoot) {
  assert.equal(process.platform, "darwin");
  assert.equal(require(path.join(packageRoot, "package.json")).version, "1.2.0-beta.15");
  const tree = file("subprocess/subprocess-local/src/process-inspector.ts");
  const Inspector = load(declarations(tree, ["quiescent", "processTree", "PosixProcessInspector",
    "PosixProcessSnapshot", "macProcessTable", "MacProcessInspector"]), "MacProcessInspector");
  const inspector = new Inspector({ exec: (cmd, args) => require("node:child_process").execFileSync(cmd, args, { encoding: "utf8" }),
    kill() { assert.fail("the child exits naturally"); } });
  const Handle = load(declarations(provider, ["delay", "raceWithDelay", "signalName", "LocalTerminalHandle"]),
    "LocalTerminalHandle", { PassThrough, constants: require("node:os").constants });
  let rawExit;
  const Service = methods(serviceTree, ["selectContainmentMode", "spawnTerminal"], {
    targetEnvironment: () => ({ PATH: "/usr/bin:/bin" }), prepareShellActivity: () => undefined,
    LocalTerminalHandle: Handle, loadNodePty: () => ({ spawn(...args) {
      const pty = require(packageRoot).spawn(...args); pty.onExit(e => { rawExit = e; }); return pty;
    } }),
  });
  const service = Object.assign(new Service(), { terminalInspector: inspector, internals: {}, terminals: new Set(),
    warnFallback() {} });
  const handle = await service.spawnTerminal({ ...spec, graceMs: 1000, argv: ["/bin/sh", "-c",
    "IFS= read -r answer; printf 'pty-receipt-%s\\n' \"$answer\"; exit 7"] });
  let output = "";
  handle.output.on("data", chunk => { output += chunk.toString("utf8"); });
  // Unblock the shell even if inspection was incomplete.
  await handle.write("ready\r");
  const result = await handle.done;
  assert.ok(handle.rootIdentity?.started);
  assert.deepEqual(result, { exitCode: 7, signal: null });
  await handle.terminate();
  assert.ok(output.includes("pty-receipt-ready")); assert.equal(service.terminals.size, 0);
  guard("topResult " + rawExit.exitCode + " " + (rawExit.signal === undefined) + " " + (rawExit.signal === 0) +
    " == .exited (some " + result.exitCode + ")");
  const b = fallback(clear, clear, "ok", false, true, true, false);
  guard("receipt " + attempt(b) + " == .ok");
}


async function main() {
  await memberChecks();
  const managedCount = await managedChecks(), fallbackCount = await fallbackChecks();
  await retryChecks(); await nativeScope(); await webChecks();
  if (process.env.DSH_MAC_NODE_PTY_ROOT) await macTerminal(process.env.DSH_MAC_NODE_PTY_ROOT);
  const lines = ["import PtyExit", "open HarnessSecurity.PtyExit", ...records];
  fs.writeFileSync(path.join(out, "PtyExitObservations.lean"), lines.join("\n") + "\n");
  console.log("DSH PTY: " + managedCount + " managed schedules, " + fallbackCount +
    " fallback schedules, identity scans, retry, systemd and web close; " + records.size + " Lean comparisons");
}
main().catch(e => { console.error(e); process.exitCode = 1; });
