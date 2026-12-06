// Compare two overlapping scheduler slots. The heap labels live in a WeakMap
// outside DSH, so the observation uses object identity even for equal payloads.
const assert = require("node:assert/strict");

module.exports = async function compareScheduledEntries(compiler, dsh, lines) {
  const {file, methods} = require("./source-fixture.cjs")(compiler, dsh);
  const {bus, execute, installFence, installTimeout, failedDeadline, installCheckpoint} = require("./waterfall-fixture.cjs")(compiler, dsh);
  const pipe = file("core/tools/src/pipeline.ts");
  const value = {content:[]};
  const carrier = {};
  const Native = methods(pipe, ["prepare","dispatch","dispatchToolBody"], {
    scopeTarget: () => carrier,
    toolAbortedBeforeDispatchResult: () => value,
    toolErrorResult: () => value,
    ToolNotFoundError: Error,
    isAborted: signal => signal.aborted,
    fuseToolSignals: (_caller, signal) => ({signal, dispose() {}}),
  });
  lines.push(
    "private def scheduled (ref : String) (yes hooks : List String) (attempts : List Nat) :=",
    "  PermissionTranslation.scheduledNativeEntry ref (fun owner k (s : Unit) =>",
    "    (s, some (owner == ref && yes.contains k))) () id true hooks attempts");
  const encode = items => "[" + items.map(x => JSON.stringify(x)).join(",") + "]";
  const modes = ["enter","deny","guard","veto","aborted","missing"];
  for (const first of modes) for (const second of modes) {
    const slot = new Native(), ctx = bus(), refs = new WeakMap(), rows = new Map();
    const states = new WeakMap(), calls = [];
    let release, timer;
    const bothStarted = new Promise((resolve,reject) => {
      release = resolve;
      timer = setTimeout(() => reject(Error("second parallel slot did not reach preparation")), 5000);
    });
    for (const [id,mode] of [["left",first],["right",second]]) {
      rows.set(id,{mode,reads:[],gateReads:0,cancelReads:0,body:[]});
      calls.push({id,name:id,arguments:'{"value":1}'});
    }
    slot.ctx = ctx;
    installFence(ctx,{ctx,session:{}});
    slot.createExecution = input => {
      const frame = {...input};
      refs.set(frame, input.callId);
      states.set(frame,{callerSignal:input.signal,bodyInvoked:false});
      if (input.callId === "right") release();
      return {kind:"ready",exec:frame};
    };
    ctx.on("tools/pre-execute", frame => {
      const row = rows.get(refs.get(frame));
      return {get kind() {
        const read = row.gateReads++;
        if (read === 1) row.reads.push(["cancel",false]);
        if (read === 2) row.reads.push(["allow",row.mode !== "deny"]);
        return row.mode === "deny" ? "deny" : "allow";
      }};
    });
    ctx.on("tools/execute", async (frame,next) => {
      const row = rows.get(refs.get(frame));
      await bothStarted;
      if (row.mode === "veto") return value;
      let checked = false;
      frame.signal = {get aborted() {
        const cancelled = row.mode === "aborted";
        if (!checked) row.reads.push(["aborted",cancelled]);
        checked = true;
        return cancelled;
      }};
      return next();
    });
    slot.callerCancelled = frame => {
      const row = rows.get(refs.get(frame)), read = row.cancelReads++;
      if (read === 1) row.reads.push(["callerAtAsk",false]);
      if (read === 2) row.reads.push(["callerLate",false]);
      return false;
    };
    slot.tools = {checkGuards(frame) {
      const row = rows.get(refs.get(frame)), denied = row.mode === "guard";
      row.reads.push(["guardDenied",denied]);
      return denied ? {reason:"fixture"} : undefined;
    }};
    slot.cancellationStates = {get(frame) {
      const row = rows.get(refs.get(frame));
      row.reads.push(["missingState",false]);
      return states.get(frame);
    }};
    slot.resolveExecution = name => {
      const row = rows.get(name);
      row.reads.push(["found",row.mode !== "missing"]);
      return row.mode === "missing" ? undefined : {execute(_args, frame) {
        row.body.push({ref:refs.get(frame),reads:row.reads.slice()});
        return value;
      }};
    };
    slot.executionMode = () => ({kind:"parallel"});
    slot.materializeFinalResult = slot.createSuccessResult = () => value;
    slot.normalizeDispatchResult = (_exec,result) => result;
    slot.deferredContexts = {get:() => []};
    slot.wrapperFailureResult = (_exec,error) => {throw error;};
    slot.complete = (_frame,outcome) => outcome.result;
    try {
      await execute({calls,signal:new AbortController().signal},slot,() => 2);
    } finally {
      clearTimeout(timer);
    }
    for (const [id,row] of rows) {
      const yes = ["allow","found"].filter(k => k === "allow" ? row.mode !== "deny" : row.mode !== "missing");
      if (row.mode === "aborted") yes.push("aborted");
      if (row.mode === "guard") yes.push("guardDenied");
      const term = 'scheduled '+JSON.stringify(id)+' '+encode(yes)+' ["wrapper"] '+(row.mode === "veto" ? "[]" : "[0]");
      assert.ok(row.body.length <= 1);
      let expected = "none";
      if (row.body.length) {
        const {ref,reads} = row.body[0];
        assert.equal(typeof ref, "string");
        const log = reads.map(([k,v]) => "("+JSON.stringify(k)+","+v+")").join(",");
        expected = "some ("+JSON.stringify(ref)+",["+log+"])";
      }
      lines.push("#guard ("+term+") == "+expected);
    }
  }

  // Run those same four production methods with the shipped timeout and
  // checkpoint handlers. Record the reference delivered to the inert tool.
  lines.push("private def stock (yes : List String) (order lookup budget deadline aborted : Bool)",
    "    (flush : Checkpoint.Status) := (PermissionTranslation.stockNativeEntry \"stock\"",
    "  (fun _ k (s : Unit) => (s,some (yes.contains k))) () id true order lookup budget deadline aborted flush).map Prod.fst");
  for (const order of [true,false]) {
    for (const mode of ["noBudget","ok","lookup","deadline","flush","cancel","missingTool","guard","deny"]) {
      const ctx = bus(), slot = new Native(), controller = new AbortController();
      const session = {}, agent = {session}, states = new WeakMap(), labels = new WeakMap(), entered = [];
      const budget = mode !== "noBudget";
      const timeout = mode === "deadline" ? failedDeadline : installTimeout;
      installFence(ctx,{ctx,session});
      ctx.tools = {get() {
        if (mode === "lookup") throw Error("fixture lookup");
        return budget ? {timeoutMs:50} : {};
      }};
      ctx.sessions = {async flush(observed) {
        assert.equal(observed,session);
        if (mode === "flush") throw Error("fixture flush");
        if (mode === "cancel") controller.abort();
      }};
      for (const install of (order ? [timeout,installCheckpoint] : [installCheckpoint,timeout])) install(ctx);
      if (mode === "deny") ctx.on("tools/pre-execute", () => ({kind:"deny",reason:"fixture"}));
      slot.ctx = ctx;
      slot.executionMode = () => ({kind:"exclusive"});
      slot.createExecution = input => {
        const frame = {...input};
        labels.set(frame,input.callId);
        states.set(frame,{callerSignal:input.signal,bodyInvoked:false});
        return {kind:"ready",exec:frame};
      };
      slot.callerCancelled = frame => states.get(frame).callerSignal.aborted;
      slot.cancellationResult = () => value;
      slot.tools = {checkGuards:() => mode === "guard" ? {reason:"fixture"} : undefined};
      slot.cancellationStates = states;
      slot.resolveExecution = () => mode === "missingTool" ? undefined : {execute(_args,frame) {
        entered.push(labels.get(frame));
        return value;
      }};
      slot.deferredContexts = {get:() => []};
      slot.normalizeDispatchResult = (_exec,result) => result;
      slot.materializeFinalResult = slot.createSuccessResult = () => value;
      slot.wrapperFailureResult = (_exec,error) => {
        assert.equal(error.message,"fixture "+mode);
        return value;
      };
      slot.complete = (_frame,outcome) => outcome.result;
      await execute({calls:[{id:"stock",name:"probe",arguments:"{}"}],agent,signal:controller.signal},slot,() => 1);
      const yes = [];
      if (mode !== "deny") yes.push("allow");
      if (mode === "guard") yes.push("guardDenied");
      if (mode !== "missingTool") yes.push("found");
      const term = ["stock",encode(yes),order,mode !== "lookup",budget,mode !== "deadline",
        mode === "cancel",mode === "flush" ? ".failed" : ".ok"].join(" ");
      assert.ok(entered.length <= 1);
      if (entered.length) assert.equal(typeof entered[0],"string");
      lines.push("#guard ("+term+") == "+(entered.length ? "some "+JSON.stringify(entered[0]) : "none"));
    }
  }
};
