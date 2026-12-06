const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { file, declarations, methods, load } = require("./source-fixture.cjs")(compiler, dsh);
const source = name => file("subprocess/subprocess-local/src/" + name + ".ts");
const tree = source("spawn"), index = source("index");
const makeOwner = load("function factory(process, sleepTick, signalTree) {" +
  declarations(tree, ["fallbackOwner"]) + "\nreturn fallbackOwner; }", "factory");
const inspect = load(declarations(source("process-inspector"),
  ["parseProcStat", "readLinuxStat", "quiescent", "linuxProcessGroupLiveMember"]), "linuxProcessGroupLiveMember");
const waitWithAbort = load(declarations(source("managed-owner"), ["waitWithAbort"]), "waitWithAbort");
const bind = load(declarations(tree, ["bindManagedProcess"]), "bindManagedProcess",
  { waitWithAbort, prepareManagedProcessBinding: () => ({}) });
const flush = () => new Promise(resolve => setImmediate(resolve));
const flags = [false, true];
const platforms = { mac: "darwin", linux: "linux", windows: "win32" };
const codes = { present: "", absent: "ESRCH", denied: "EPERM", otherError: "EIO" };
const checks = ["import FallbackRange", "open HarnessSecurity.FallbackRange HarnessSecurity.ProcessExit",
  "private def inputs (pid settled : Bool) : List Read := do",
  "  let ex ← [false, true]", "  let sig ← [false, true]",
  "  let probe ← [Probe.present, .absent, .denied, .otherError]",
  "  let member ← [Members.unknown, .quietOnly, .executing]",
  "  return ⟨pid, settled, ex, sig, probe, member⟩"];
const guard = x => checks.push("#guard " + x);
const list = values => "[" + values.join(", ") + "]";

async function pollingMatrix() {
  let count = 0;
  for (const [tag, platform] of Object.entries(platforms)) for (const pid of flags) for (const settled of flags) {
    const values = [];
    for (const ex of flags) for (const sig of flags) for (const code of Object.values(codes))
      for (const member of [undefined, false, 37]) {
        const direct = Promise.withResolvers();
        const child = { exitCode: ex ? null : 0, signalCode: sig ? null : "SIGTERM" };
        let waits = 0;
        const host = { kill(group, signal) {
          assert.equal(group, -37); assert.equal(signal, 0);
          if (code) throw Object.assign(Error(code), { code });
        } };
        const owner = makeOwner(host, () => { waits++; return new Promise(() => {}); }, assert.fail)(
          platform, pid ? 37 : undefined, child, assert.fail, () => member, direct.promise);
        if (settled) direct.resolve();
        await Promise.resolve();
        let returned = false;
        owner.waitForExit().then(() => { returned = true; });
        await flush();
        assert.equal(waits, Number(!returned));
        values.push(!returned);
        count++;
      }
    guard("(inputs " + pid + " " + settled + ").map (alive ." + tag + ") == " + list(values));
  }
  return count;
}

function inspectorMatrix() {
  // Exercise the actual stat parser as well as enumeration. Unreadable and
  // malformed rows both map to 'other' for this group-membership question.
  const states = [null, "broken", "foreign", "Z", "X", "x", "R", "S"];
  function row(state) {
    if (["Z", "X", "x"].includes(state)) return ".quiet";
    if (["R", "S"].includes(state)) return ".live";
    return ".other";
  }
  function stat(pid, state) {
    if (state === null) throw Error("unreadable row");
    if (state === "broken") return "truncated";
    return pid + " (test name) " + [state === "foreign" ? "R" : state, 1,
      state === "foreign" ? 100 : 37, 37, 0, 0, ...Array(13).fill(0), 123].join(" ");
  }
  const seen = new Map();
  let count = 0;
  for (const cached of [null, "Z", "foreign", "R"]) for (const readable of flags)
    for (const first of states) for (const second of states) {
      const statesByPid = { 20: cached, 21: first, 22: second };
      const answer = inspect(37, cached === null ? undefined : 20, {
        readFile(name) { const pid = name.split("/")[2]; return stat(pid, statesByPid[pid]); },
        readDir() { if (!readable) throw Error("directory unavailable"); return ["self", "21", "22"]; },
      });
      const call = "members " + row(cached) + " " + readable + " " + list([row(first), row(second)]);
      const result = answer === undefined ? ".unknown" : answer === false ? ".quietOnly" : ".executing";
      if (seen.has(call)) assert.equal(seen.get(call), result); else seen.set(call, result);
      count++;
    }
  for (const [input, actual] of seen) guard(input + " == " + actual);
  return count;
}

function selectModes() {
  let count = 0;
  for (const platform of Object.values(platforms)) for (const kind of ["ordinary", "terminal"])
    for (const scope of flags) for (const job of flags) {
      const Actual = methods(index, ["selectContainmentMode"], { probeWindowsJob: () => job });
      const service = Object.assign(new Actual(), { internals: { platform },
        linuxScope: { select: () => ({ kind: scope ? "scope" : "fallback" }) },
        ctx: { logger: { debug() {} } }, warnFallback() {} });
      guard("Pure.localContainment " + JSON.stringify(platform) + " " + JSON.stringify(kind) +
        " " + scope + " " + job + " == " + JSON.stringify(service.selectContainmentMode(kind)));
      count++;
    }
  return count;
}

async function registryTrace(tag, probes, members, stopOnSignal = false) {
  const direct = Promise.withResolvers();
  const clock = [], trace = [];
  const child = { exitCode: null, signalCode: null };
  let position = 0, settled = false;
  const recordPoll = () => trace.push("(.poll ⟨true, " + settled + ", " + (child.exitCode === null) +
    ", true, ." + probes[position] + ", ." + members[position] + "⟩)");
  const host = { kill(group, sig) {
    assert.equal(group, -37); assert.equal(sig, 0);
    recordPoll();
    const code = codes[probes[position]];
    if (code) throw Object.assign(Error(code), { code });
  } };
  const nativeOwner = makeOwner(host, () => {
    const tick = Promise.withResolvers(); clock.push(tick); return tick.promise;
  }, assert.fail)(platforms[tag], 37, child, assert.fail, () =>
    ({ quietOnly: false, executing: 37, unknown: undefined })[members[position]], direct.promise);
  const owner = { ...nativeOwner, async waitForExit() {
    await nativeOwner.waitForExit(); trace.push("(.callback .ownerOK)");
  } };
  const handle = bind({ graceMs: 10, stdio: { stdin: "ignore", stdout: "inherit", stderr: "inherit" } },
    { direct: direct.promise, stdin: null, stdout: null, stderr: null, owner });
  const Service = methods(index, ["spawn"], {
    validateSubprocessSpec() {}, targetEnvironment: () => ({}), spawnSubprocess: () => handle,
  });
  const service = Object.assign(new Service(), { live: new Set(), selectContainmentMode: () => "fallback" });
  service.spawn({});
  const check = () => guard("((run false {} (callbacks ." + tag + " false " + list(trace) +
    ")).release == .removed) == " + !service.live.has(handle));
  trace.push("(.callback .wait)");
  const wait = handle.waitForExit();
  await flush();
  check();
  settled = true; child.exitCode = 0;
  trace.push("(.callback .directOK)");
  direct.resolve({ exitCode: 0, signal: null });
  await flush();
  check();
  if (stopOnSignal) {
    position = 1;
    trace.push("(.callback .terminate)");
    // waitForExit already has an outstanding tick. The synchronous signal()
    // reads absence before that tick resumes and marks the owner stopped.
    handle.terminate();
    assert.equal(service.live.size, 1);
    check();
    const readsBeforeTick = trace.filter(e => e.startsWith("(.poll ")).length;
    assert.equal(clock.length, 1);
    clock.shift().resolve();
    await flush();
    check();
    assert.equal(trace.filter(e => e.startsWith("(.poll ")).length, readsBeforeTick);
  } else for (position = 1; position < probes.length; position++) {
    assert.equal(clock.length, 1);
    clock.shift().resolve();
    await flush();
    check();
  }
  assert.equal(clock.length, 0);
  assert.equal(service.live.size, 0);
  assert.equal(await wait, true);
}

async function main() {
  const polls = await pollingMatrix(), rows = inspectorMatrix(), modes = selectModes();
  await registryTrace("mac", ["present", "denied", "absent"], ["unknown", "unknown", "unknown"]);
  await registryTrace("mac", ["present", "otherError"], ["unknown", "unknown"]);
  await registryTrace("linux", ["present", "present", "present", "present"],
    ["quietOnly", "unknown", "executing", "quietOnly"]);
  await registryTrace("mac", ["present", "absent"], ["unknown", "unknown"], true);
  fs.writeFileSync(path.join(out, "FallbackRangeObservations.lean"), checks.join("\n") + "\n");
  console.log("Fallback range: " + polls + " polls, " + rows + " Linux read fixtures, " +
    modes + " mode selections and 4 registry traces");
}
main().catch(e => { console.error(e); process.exitCode = 1; });
