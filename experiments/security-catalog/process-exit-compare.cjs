const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { file, load, declarations, methods } = require("./source-fixture.cjs")(compiler, dsh);
const source = name => file("subprocess/subprocess-local/src/" + name + ".ts");
const waitWithAbort = load(declarations(source("managed-owner"), ["waitWithAbort"]), "waitWithAbort");
const binding = declarations(source("spawn"), ["bindManagedProcess"]);
const flush = () => new Promise(resolve => setImmediate(resolve));
const checks = ["import ProcessExit", "open HarnessSecurity.ProcessExit"];
const guard = condition => checks.push("#guard " + condition);
const spec = { graceMs: 10, stdio: { stdin: "inherit", stdout: "inherit", stderr: "inherit" } };

function fixture(cleanup) {
  const direct = Promise.withResolvers();
  const timers = new Set(), reads = [], signals = [];
  let ownerWait;
  const bind = load(binding, "bindManagedProcess", {
    waitWithAbort, prepareManagedProcessBinding: () => ({}),
    setTimeout(callback) { timers.add(callback); return callback; },
    clearTimeout: timer => timers.delete(timer),
  });
  const handle = bind(spec, {
    stdin: null, stdout: null, stderr: null, direct: direct.promise,
    owner: {
      waitForExit() {
        ownerWait = Promise.withResolvers();
        reads.push(ownerWait);
        return ownerWait.promise;
      },
      signal: sig => signals.push(sig), terminateForHostExit() {},
      ...(cleanup ? { cleanup() {} } : {}),
    },
  });
  let hostExits = 0;
  const Actual = methods(source("index"), ["spawn", "disposeManagedProcesses"], {
    validateSubprocessSpec() {}, targetEnvironment: () => ({}), spawnSubprocess: () => handle,
  });
  const service = Object.assign(new Actual(), {
    live: new Set(), terminals: new Set(), controlChannels: new Set(),
    selectContainmentMode: () => "fallback", terminateForHostExit() { hostExits++; },
  });
  service.spawn(spec);
  const subscriptions = [];
  const perform = {
    wait() { subscriptions.push(handle.waitForExit().catch(() => false)); },
    terminate() { handle.terminate(); },
    grace() { for (const timer of [...timers]) { timers.delete(timer); timer(); } },
    directOK() { direct.resolve({ exitCode: 0, signal: null }); },
    directError() { direct.reject(Error("direct result unavailable")); },
    ownerOK() { ownerWait?.resolve(); },
    ownerError() { ownerWait?.reject(Error("range observation unavailable")); },
  };
  return { service, handle, perform, reads, signals, hostExits: () => hostExits };
}

async function trace(events, cleanup) {
  const f = fixture(cleanup);
  const prefix = [];
  for (const event of events) {
    f.perform[event]();
    prefix.push("." + event);
    await flush();
    const args = cleanup + " {} [" + prefix.join(", ") + "]";
    guard("((run " + args + ").release == .removed) == " + !f.service.live.has(f.handle));
    guard("ordinarySignals " + args + " == [" + f.signals.map(s => JSON.stringify(s)).join(", ") + "]");
  }
  const args = cleanup + " {} [" + prefix.join(", ") + "]";
  const receipt = await f.handle.waitForExit(AbortSignal.abort());
  guard("preAbortedWait (run " + args + ") == " + receipt);
}

async function disposal(direct, range, order) {
  const f = fixture(false);
  let outcome = "pending";
  f.service.disposeManagedProcesses().then(() => { outcome = "ok"; }, () => { outcome = "error"; });
  const operations = { direct, range };
  const run = {
    direct: { ok: "directOK", error: "directError" },
    range: { ok: "ownerOK", error: "ownerError" },
  };
  for (const key of order) {
    if (operations[key] !== "pending") f.perform[run[key][operations[key]]]();
    await flush();
  }
  guard("disposeOne ." + direct + " ." + range + " == ." + outcome);
  assert.equal(f.hostExits(), Number(outcome === "error"));
  // Failure of one disposal attempt permits a subsequent independent release
  // attempt; an unconfirmed handle always remains registered in these cases.
  assert.equal(f.service.live.has(f.handle), outcome !== "ok");
}

async function nativeReceipt() {
  const cp = require("node:child_process");
  const tree = source("spawn");
  const linuxMember = load(declarations(source("process-inspector"),
    ["parseProcStat", "readLinuxStat", "quiescent", "linuxProcessGroupLiveMember"]),
    "linuxProcessGroupLiveMember", {
      DEFAULT_INTERNALS: { readFile: name => fs.readFileSync(name, "utf8"), readDir: fs.readdirSync },
    });
  const bind = load(binding, "bindManagedProcess", { waitWithAbort, prepareManagedProcessBinding: () => ({}) });
  const directResult = load(declarations(tree, ["directChildResult"]), "directChildResult");
  const owner = load(declarations(tree, ["sleepTick", "fallbackOwner"]), "fallbackOwner", {
    sleepMs: require("node:timers/promises").setTimeout,
  });
  // Keep our child alive until the bounded wait has returned. No signals are sent.
  const child = cp.spawn(process.execPath, ["-e", "process.stdin.resume()"], {
    detached: process.platform !== "win32", stdio: ["pipe", "ignore", "ignore"],
  });
  const direct = directResult(child);
  const handle = bind(spec, { direct, stdin: null, stdout: null, stderr: null,
    owner: owner(process.platform, child.pid, child, undefined, linuxMember, direct) });
  try {
    const early = await handle.waitForExit(AbortSignal.abort());
    assert.equal(early, false);
    guard("preAbortedWait (run false {} [.wait]) == " + early);
  } finally {
    child.stdin.end();
  }
  assert.deepEqual(await handle.done, { exitCode: 0, signal: null });
  assert.equal(await handle.waitForExit(AbortSignal.timeout(5000)), true);
  const confirmed = await handle.waitForExit(AbortSignal.abort());
  guard("preAbortedWait (run false {} [.wait, .directOK, .ownerOK]) == " + confirmed);
}


async function main() {
  await nativeReceipt();
  const schedules = [
    ["directOK", "ownerOK"], ["directError", "ownerOK"],
    ["wait", "ownerOK", "terminate", "grace", "directOK"],
    ["terminate", "directOK", "grace", "ownerOK", "terminate"],
    ["terminate", "directError", "ownerOK", "grace"],
    ["wait", "ownerError", "wait", "ownerOK", "directError"],
    ["directOK", "ownerError", "wait", "ownerOK"],
    ["terminate", "terminate", "grace", "grace", "ownerOK", "directOK"],
    ["wait", "wait", "directOK", "ownerError", "terminate", "ownerOK", "grace"],
    ["wait", "ownerError", "directOK", "ownerOK"],
    ["directError", "ownerError", "wait", "ownerError", "wait", "ownerOK"],
  ];
  for (const cleanup of [false, true]) {
    for (const events of schedules) await trace(events, cleanup);
  }
  for (const direct of ["pending", "ok", "error"])
    for (const range of ["pending", "ok", "error"])
      for (const order of [["direct", "range"], ["range", "direct"]]) await disposal(direct, range, order);

  const f = fixture(false), bounded = new AbortController();
  const first = f.handle.waitForExit(bounded.signal), second = f.handle.waitForExit();
  assert.equal(f.reads.length, 1);
  bounded.abort();
  assert.equal(await first, false);
  assert.equal(f.service.live.size, 1);
  f.perform.ownerOK();
  assert.equal(await second, true);
  assert.equal(await f.handle.waitForExit(bounded.signal), true);
  assert.equal(f.service.live.size, 1);
  f.perform.directOK();
  await flush();
  assert.equal(f.service.live.size, 0);
  fs.writeFileSync(path.join(out, "ProcessExitObservations.lean"), checks.join("\n") + "\n");
  console.log("DSH ordinary subprocess exit: 22 lifecycle schedules, 18 disposal schedules, shared waiter cancellation, one native child; " +
    (checks.length - 2) + " Lean comparisons");
}
main().catch(error => { console.error(error); process.exitCode = 1; });
