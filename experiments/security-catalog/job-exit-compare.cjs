const assert = require("node:assert/strict");
const { EventEmitter } = require("node:events");
const fs = require("node:fs"), path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { file, declarations, methods, load } = require("./source-fixture.cjs")(compiler, dsh);
const local = name => file("subprocess/subprocess-local/src/" + name + ".ts");
const proto = local("runner-protocol");
const parserNames = ["isRecord", "hasExactKeys", "isStringRecord", "isSerializedRunnerError",
  "parseErrorResult", "parseWindowsRunnerResult", "parseWindowsStartRequest", "isWindowsTerminateRequest",
  "serializeRunnerError", "deserializeRunnerError"];
const protocol = load(declarations(proto, parserNames), "({" + parserNames.join(",") + "})");
const parentSrc = local("windows-job"), runnerSrc = local("spawn-runner");
const launch = load(declarations(parentSrc, ["runnerIpcFailure", "isWindowsStartCancellationError",
  "WindowsJobOwner", "launchWindowsJob"]), "launchWindowsJob", {
  ...protocol, SubprocessError: Error, runnerEnvironment: () => ({}), runnerStdio: () => [],
  WINDOWS_RUNNER_SELECTION: "windows", controlPipe: () => undefined,
});
const waitWithAbort = load(declarations(local("managed-owner"), ["waitWithAbort"]), "waitWithAbort");
const bind = load(declarations(local("spawn"), ["bindManagedProcess"]), "bindManagedProcess", {
  waitWithAbort, prepareManagedProcessBinding: () => ({}), setTimeout: () => ({}), clearTimeout() {},
});
const checks = ["import JobExit", "open HarnessSecurity.JobExit HarnessSecurity.ProcessExit",
  "private def snapshot (es : List ParentEvent) : Outcome × Outcome × Bool := ",
  "  let s := es.foldl parentStep {}", "  (s.direct, s.range, (run false {} (registryEvents {} es)).release == .removed)"];
const guards = new Set();
const guard = s => guards.add("#guard " + s);
const list = events => "[" + events.map(s => "." + s).join(", ") + "]";
const flush = () => new Promise(resolve => setImmediate(resolve));
const spec = { argv: ["benign-fixture"], cwd: process.cwd(), graceMs: 1000,
  stdio: { stdin: "pipe", stdout: "inherit", stderr: "inherit" } };
const errorResult = { type: "error", error: { name: "Error", message: "fixture could not start" } };
const targetResult = { type: "target-exit", exitCode: 7 };

function parentFixture() {
  const child = Object.assign(new EventEmitter(), { stdio: Array(8).fill(null), connected: true,
    kill() {}, send(_m, ack) { ack(null); } });
  const Service = methods(local("index"), ["spawn"], {
    targetEnvironment: () => ({}), validateSubprocessSpec() {}, prepareManagedProcessBinding: () => ({}),
    launchWindowsJob: (s, env) => launch(s, env, { runnerInvocation: ["fixture-runner"], spawn: () => child }),
    bindManagedProcess: bind,
  });
  const service = Object.assign(new Service(), { live: new Set(), selectContainmentMode: () => "windows-job" });
  const handle = service.spawn(spec);
  let direct = "pending", range = "pending";
  handle.done.then(() => { direct = "ok"; }, () => { direct = "error"; });
  handle.waitForExit().then(v => { assert.equal(v, true); range = "ok"; }, () => { range = "error"; });
  const events = [];
  const observe = async () => {
    await flush();
    guard("snapshot " + list(events) + " == (." + direct + ", ." + range + ", " + !service.live.has(handle) + ")");
  };
  const deliver = async (event, value) => {
    events.push(event);
    switch (event) {
      case "spawn": child.emit("spawn"); break;
      case "target": child.emit("message", value ?? targetResult); break;
      case "startError": child.emit("message", value ?? errorResult); break;
      case "malformed": child.emit("message", value ?? { type: "target-exit", exitCode: -1 }); break;
      case "cleanExit": child.emit("exit", 0, null); break;
      case "badExit": child.emit("exit", 127, null); break;
      case "disconnect": child.connected = false; child.emit("disconnect"); break;
      case "processError": child.emit("error", Error("process error")); break;
      case "startSendFailure": child.startAck(Error("unavailable IPC")); break;
      case "terminateAckFailure":
        child.send = (_m, ack) => { child.terminationAck = ack; };
        handle.terminate(); child.terminationAck(Error("terminate callback error")); break;
      case "terminateThrow":
        child.send = () => { throw Error("terminate send threw"); };
        handle.terminate(); break;
      default: assert.fail(event);
    }
    await observe();
  };
  return { child, events, deliver, observe, state: () => [direct, range, service.live.has(handle)] };
}

function permutations(xs) {
  return xs.length ? xs.flatMap((x, i) =>
    permutations(xs.filter((_, j) => j !== i)).map(rest => [x, ...rest])) : [[]];
}

async function parentCases() {
  const schedules = [["processError"], ["spawn", "processError"], ["spawn", "startSendFailure", "target", "cleanExit"],
    ["spawn", "target", "target", "cleanExit"], ["spawn", "target", "cleanExit", "target"],
    ["spawn", "malformed", "target", "cleanExit"], ["spawn", "cleanExit", "startSendFailure", "target"]];
  for (const failure of ["terminateAckFailure", "terminateThrow"]) {
    schedules.push(["spawn", failure, "target", "cleanExit"], ["spawn", "target", failure, "cleanExit"]);
  }
  for (const result of ["target", "startError"]) for (const exit of ["cleanExit", "badExit"])
    for (const order of permutations([result, exit, "disconnect"])) schedules.push(["spawn", ...order]);
  for (const schedule of schedules) {
    const f = parentFixture();
    f.child.send = (m, ack) => { if (m.type === "start") f.child.startAck = ack; else ack(null); };
    for (const e of schedule) await f.deliver(e);
  }
  for (const invalid of [null, {}, { type: "other" }, { ...targetResult, extra: 0 },
    { type: "target-exit", exitCode: 0.5 }, { type: "target-exit", exitCode: 2 ** 53 },
    { type: "error", error: { name: "Error" } }, { type: "error", error: { name: "E", message: "", code: 1 } }]) {
    const f = parentFixture();
    await f.deliver("spawn"); await f.deliver("malformed", invalid); await f.deliver("cleanExit");
    assert.deepEqual(f.state(), ["error", "error", true]);
  }
  return schedules.length;
}

const abiNames = ["JobObjectBasicAccountingInformation", "JOBOBJECT_BASIC_ACCOUNTING_SIZE",
  "JOBOBJECT_BASIC_ACCOUNTING_ACTIVE_PROCESSES_OFFSET", "JobObjectExtendedLimitInformation",
  "JOBOBJECT_EXTENDED_LIMIT_SIZE", "JOBOBJECT_EXTENDED_LIMIT_FLAGS_OFFSET", "JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE",
  "CREATE_SUSPENDED", "CREATE_UNICODE_ENVIRONMENT", "STARTF_USESTDHANDLES", "STARTF_USESHOWWINDOW",
  "SW_HIDE", "HANDLE_FLAG_INHERIT", "STARTUPINFOW_SIZE"];
const abi = load(declarations(file("subprocess/win32-process/src/abi.ts"), abiNames), "({" + abiNames.join(",") + "})");
const proc = file("subprocess/win32-process/src/process.ts");
const isJobEmpty = load(declarations(proc, ["isJobEmpty"]),
  "isJobEmpty", { abi, throwLastError() { throw Error("query failed"); } });
const createNative = load(declarations(proc, ["quoteArg", "buildCommandLine", "compareWindowsEnvironmentKeys",
  "encodeWindowsEnvironment", "createKillOnCloseJob", "closeBestEffort", "UV_INVALID_OS_FILE_HANDLE",
  "UV_INVALID_FILE_DESCRIPTOR", "descriptorHandle", "targetCarrierHandles", "spawnJobProcess", "spawnCurrentTokenJobProcess"]),
  "spawnCurrentTokenJobProcess", { abi, isNullPtr: p => p == null || p === 0n, allocStartupInfo: () => ({}),
    allocProcessInfo: () => ({}), freeNative() {}, encodeStartupInfo() {}, decodeProcessInfo: slot => slot.value,
    throwWin32(_api, name) { throw Object.assign(Error(name), { api: name }); },
    throwLastError(_api, name) { throw Error(name); },
  });
const closeChecked = load(declarations(proc, ["closeHandleChecked"]), "closeHandleChecked", {
  throwLastError(_api, name) { throw Error(name); },
});
const makeRunner = load("function factory(setInterval, clearInterval) { " +
  declarations(runnerSrc, ["nodeSpawnError", "windowsPathNotFoundError", "windowsStartCancelledError", "sendMessage",
    "WindowsJobRunner"]) + "; return WindowsJobRunner; }", "factory", { ...protocol, Win32Error: Error });
const jobId = 81n, directId = 27n;
async function integrated(variant) {
  const f = parentFixture();
  const sends = [], packets = [], revents = [], wire = [];
  const runnerEvent = e => { revents.push(e); wire.push("(.runner (." + e + "))"); };
  const parentEvent = async (e, packet) => {
    await f.deliver(e, packet);
    if (!acquired) return;
    wire.push("(.parent ." + e + ")");
    guard("((run false {} (registryEvents { facts := { spawned := true } } (parentPart [" +
      wire.join(", ") + "]))).release == .removed) == " + !f.state()[2]);
  };
  let tick, directCode, active = 2, failRead = false, failClose = false, acquired = false;
  const host = Object.assign(new EventEmitter(), { env: {}, connected: true,
    send(packet, ack) { sends.push({ packet, ack }); },
    disconnect() { this.connected = false; },
  });
  f.child.send = (packet, ack) => { packets.push(packet); ack(null); };
  const Runner = makeRunner(fn => { tick = fn; return 1; }, () => { tick = undefined; });
  let assigned, counted, jobClosed, closePurpose, resumed = false;
  const api = {
    createJobObjectW: () => jobId, setInformationJobObject(j, kind, info) {
      assert.equal(j, jobId); assert.equal(kind, 9); assert.equal(info.readUInt32LE(16), 0x2000); return 1;
    },
    createProcessW(app, _cmd, _pa, _ta, inherit, flags, _env, _cwd, _si, output) {
      assert.equal(app, "fixture.exe"); assert.equal(inherit, 1); assert.equal(flags, 0x404);
      output.value = { hProcess: directId, hThread: 16n, dwProcessId: 998 }; return 1;
    },
    assignProcessToJobObject(j, process) {
      assert.equal(process, directId); assigned = j; return Number(variant !== "assignFailure");
    },
    resumeThread(thread) {
      assert.equal(thread, 16n); assert.equal(assigned, jobId);
      resumed = variant !== "resumeFailure"; return resumed ? 1 : 0xffffffff;
    },
    closeHandle(h) {
      if (closePurpose === "ordinary process Job") { jobClosed = h; if (failClose) return 0; }
      return 1;
    },
    uvGetOsfhandle: fd => BigInt(fd + 20), setHandleInformation: () => 1, terminateProcess: () => 1,
    getLastError: () => 5,
    queryInformationJobObject(job, infoClass, bytes, size, reserved) {
    counted = job; assert.equal(job, jobId); assert.equal(infoClass, 1); assert.equal(size, 48); assert.equal(reserved, null);
    bytes.fill(0xff); bytes.writeUInt32LE(active, 40); return failRead ? 0 : 1;
  } };
  const runner = new Runner(spec.argv, host, { resolveWindowsExecutable: () =>
    variant === "notFound" ? undefined : "fixture.exe", loadWin32ProcessBindings: () => api,
    spawnCurrentTokenJobProcess(bindings, options) {
      const child = createNative(bindings, options); assert.equal(resumed, true); acquired = true; return child;
    },
    closeFileDescriptor() {}, pollProcessExit(_api, h) { assert.equal(h, directId); return directCode; },
    isJobEmpty, closeHandleChecked(_api, h, why) {
      closePurpose = why;
      try { closeChecked(api, h, why); } finally { closePurpose = undefined; }
    }, terminateJob() {},
  });
  const rc = runner.run();
  const record = async () => {
    await flush();
    if (!acquired) return;
    const status = host.exitCode === undefined ? "pending" : host.exitCode === 0 ? "ok" : "error";
    const observed = [runner.resultDelivered, "." + status];
    guard("(let s := " + list(revents) + ".foldl runnerStep ({} : Runner); " +
      "(s.send.delivered, s.status)) == (" + observed.join(", ") + ")");
  };
  const poll = async () => {
    const hadJob = runner.jobHandle !== undefined, hadProcess = runner.processHandle !== undefined;
    tick();
    if (hadProcess && directCode !== undefined) runnerEvent("targetExit");
    if (hadJob && !failRead) runnerEvent("account " + active + " " + !failClose);
    if (failRead || failClose) {
      runnerEvent("reportFailure");
      if (runner.finished) runnerEvent("finishFailure");
    }
    await record();
  };
  const ack = async (success = true) => {
    sends[0].ack(success ? null : Error("IPC failed"));
    if (success) runnerEvent("ack");
    await flush();
    if (host.exitCode === 127) runnerEvent("finishFailure");
    await record();
  };
  const receive = () => parentEvent(sends[0].packet.type === "target-exit" ? "target" : "startError", sends[0].packet);
  await parentEvent("spawn");
  if (variant === "cancel") host.emit("message", { type: "terminate" });
  host.emit("message", packets[0]); await flush(); await flush();
  if (acquired) {
    await record();
    if (variant === "emptyFirst") { active = 0; await poll(); }
    if (variant === "readFailureBeforeResult") { failRead = true; await poll(); }
    else {
      directCode = 7; await poll();
      if (variant === "closeFailure") { active = 0; failClose = true; await poll(); }
    }
  }
  assert.equal(sends.length, 1);
  if (variant === "lostAck") { await ack(false); }
  else {
    if (variant !== "lateMessage") await receive();
    await ack();
    if (acquired && !runner.finished) { active = 0; await poll(); }
  }
  await rc;
  await parentEvent(host.exitCode === 0 ? "cleanExit" : "badExit");
  if (variant === "lateMessage") { assert.deepEqual(f.state(), ["pending", "pending", true]); await receive(); }
  await parentEvent("disconnect");
  const expected = ["lostAck", "readFailureBeforeResult", "closeFailure", "assignFailure", "resumeFailure"].includes(variant) ? "error" : "ok";
  if (acquired && expected === "ok") {
    assert.equal(jobClosed, jobId);
    for (const [fn, value] of [["jobAssignedHandle", assigned], ["jobCountedHandle", counted], ["jobClosedHandle", jobClosed]])
      guard("Pure." + fn + " " + jobId + " " + directId + " == " + value);
  }
  assert.equal(f.state()[1], expected); assert.equal(f.state()[2], expected !== "ok");
}
async function main() {
  const parentSchedules = await parentCases();
  const variants = ["normal", "emptyFirst", "lateMessage", "closeFailure", "readFailureBeforeResult",
    "lostAck", "notFound", "cancel", "assignFailure", "resumeFailure"];
  for (const v of variants) await integrated(v);
  checks.push(...guards);
  fs.writeFileSync(path.join(out, "JobExitObservations.lean"), checks.join("\n") + "\n");
  console.log("DSH Windows Job: " + parentSchedules + " parent schedules, 8 malformed packets, " +
    variants.length + " linked runner histories, " + guards.size + " Lean comparisons");
}
main().catch(e => { console.error(e); process.exitCode = 1; });
