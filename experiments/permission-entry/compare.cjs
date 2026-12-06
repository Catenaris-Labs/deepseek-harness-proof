// Run pinned production scheduler functions with a harmless tool that records
// its slot number. Feed the *same* callback decisions to the source projection.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [lsc, piFile, dshRoot, work] = process.argv.slice(2);
const {ts, parse, decl} = require("../lemmascript-catalog/source.cjs")(lsc);
function load(source, names, bindings = {}) {
  const js = ts.transpileModule(source, {compilerOptions: {
    target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS
  }}).outputText;
  return Function("exports", ...Object.keys(bindings), js + "\nreturn {" + names.join(",") + "}")({}, ...Object.values(bindings));
}
const tree = file => parse(fs.readFileSync(file,"utf8"));
const body = root => root.statements.filter(s => !ts.isImportDeclaration(s)).map(s => s.getText()).join("\n");
const proj = tree(path.join(work,"PermissionProgram.ts"));
const p = load(body(proj), proj.statements.map(s => s.name.text));
const pi = load(body(tree(piFile)), ["executeToolCalls","runToolCall"], {
  PI_ATTRIBUTION: "", validateToolArguments: (_tool, call) => call.arguments
});
const dir = path.join(dshRoot,"packages/core/tools/src");
const batch = load(body(tree(path.join(dir,"batch.ts"))), ["executeToolBatch"], {
  ToolBatchExecutionError: class extends Error {constructor(error) {super(String(error));}}
});
const pipeline = tree(path.join(dir,"pipeline.ts"));
const methods = ["prepare","serviceAsk","dispatch","dispatchToolBody","callerCancelled"].map(n => decl(pipeline,n).getText());
const functions = ["isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult","approvalDenial"].map(n => decl(pipeline,n).getText());
const {Slot} = load(functions.join("\n") + "\nclass Slot {" + methods.join("\n") + "}", ["Slot"], {
  APPROVAL_ERROR_NAME:"ApprovalError", APPROVAL_REJECTED:"rejected", APPROVAL_CANCELLED:"cancelled", APPROVAL_UNAVAILABLE:"unavailable",
  scopeTarget: () => undefined, TOOL_ABORTED_BEFORE_DISPATCH: "aborted", toolErrorResult: e => ({content:[], isError:true})
});

const observations = ["import SourcePermissions","open PermissionEntry"];
function record(term,method,source,actual) {
  observations.push("#guard ("+term+") == "+actual, "#guard ("+method+") == some "+actual,
    "#guard ("+source+") == some "+actual);
}

async function piCase(route, policy, abortInHook = false, lateAbort = false) {
  const controller = new AbortController();
  const seen = [], entered = [];
  const tool = {name:"probe", execute:async (_id, args) => {
    entered.push(args.slot);
    return {content:[],details:{}};
  }};
  const calls = policy.map((_,slot) => ({type:"toolCall", name:"probe", id:String(slot), arguments:{slot}}));
  const assistantMessage = {content:calls};
  const context = {tools:[tool]};
  const beforeToolCall = async ({args}) => {
    const slot = args.slot;
    seen.push(slot);
    if (abortInHook || (lateAbort && slot === policy.length-1)) controller.abort();
    if (policy[slot] === "throw") throw Error("callback failed");
    return {block:policy[slot] === "block"};
  };
  const config = {toolExecution:route === "serial" ? "sequential" : "parallel", beforeToolCall};
  if (route === "direct") {
    for (const c of calls) await pi.runToolCall(c,{tools:[tool],context,assistantMessage,beforeToolCall,signal:controller.signal});
  } else {
    await pi.executeToolCalls(context,assistantMessage,config,controller.signal,async () => {});
  }
  const expected = seen.filter(slot => {
    const kind = policy[slot] === "throw" ? p.piFailure() :
      p.piAfterHook(policy[slot] === "block", abortInHook || (lateAbort && slot === policy.length-1));
    if (route === "serial") return p.piSerial(kind);
    if (route === "direct") return p.piDirect(kind);
    return p.piParallel(kind,controller.signal.aborted);
  });
  assert.deepEqual(entered, expected);
  for (const i of seen) {
    const args = [policy[i] === "block",abortInHook || (lateAbort && i === policy.length-1),
      policy[i] === "throw",controller.signal.aborted];
    const inputs = "."+route+" "+args.join(" ");
    record("piMayEnter "+inputs, "Methods.piEntry "+inputs, "Source.piEntry "+inputs, entered.includes(i));
  }
  if (!abortInHook && !lateAbort) assert.equal(seen.length, policy.length);
}

async function dshCase(mode, policy) {
  const slot = new Slot();
  const entered = [], attempts = [], signal = new AbortController().signal;
  slot.executionMode = () => ({kind:mode});
  slot.cancellationStates = new WeakMap();
  slot.deferredContexts = new WeakMap();
  slot.createExecution = exec => {
    slot.cancellationStates.set(exec, {callerSignal:signal, bodyInvoked:false});
    slot.deferredContexts.set(exec, []);
    return {kind:"ready", exec};
  };
  slot.ctx = {get:() => ({request:async ({callId}) => policy[Number(callId)]}), waterfall: async (_carrier, event, exec, next) => {
    if (event === "tools/execute") return next();
    assert.equal(event,"tools/pre-execute");
    const idx = exec.arguments.slot;
    attempts.push(idx);
    if (policy[idx] === "throw") throw Error("callback failed");
    const gate = ["rejected","allowed-once"].includes(policy[idx]) ? "ask" : policy[idx] === "deny" ? "deny" : "allow";
    return {kind:gate, reason:"policy"};
  }};
  slot.tools = {checkGuards: exec => policy[exec.arguments.slot] === "guard" ? {reason:"guard"} : undefined};
  slot.resolveExecution = () => ({execute:async args => {entered.push(args.slot); return {content:[]};}});
  slot.createSuccessResult = (_exec,_tool,value) => value;
  slot.normalizeDispatchResult = (_exec,result) => result;
  slot.materializeFinalResult = value => value;
  slot.complete = async (_exec,outcome) => outcome.result;
  const calls = policy.map((_,i) => ({id:String(i),name:"probe",arguments:JSON.stringify({slot:i})}));
  await batch.executeToolBatch({calls,signal,agent:{}},slot,() => 3);
  assert.equal(attempts.length,calls.length);
  const expected = attempts.filter(i => {
    const ask = ["rejected","allowed-once"].includes(policy[i]);
    const gate = ask ? "ask" : policy[i] === "deny" ? "deny" : "allow";
    const decision = p.dshEffective(gate, policy[i] === "rejected" ? "deny" : "allow");
    const answer = policy[i] === "rejected" ? "deny" : "allow";
    const selectors = JSON.stringify(gate)+" "+JSON.stringify(answer);
    const inputs = [policy[i] === "guard",false,false,policy[i] === "throw",true,false,true].join(" ");
    record("dshMayEnter (Pure.dshEffective "+selectors+") "+inputs,
      "Methods.dshEntry "+selectors+" "+inputs, "Source.dshEntry "+selectors+" "+inputs, entered.includes(i));
    const k = policy[i] === "throw" ? p.dshFailure() :
      p.dshPrepare(decision,policy[i] === "guard",false,false);
    return p.dshDispatch(k) && p.dshNativeBody(true,false,true);
  });
  assert.deepEqual(entered,expected);
}

(async () => {
  let piCases = 0, dshCases = 0;
  for (const route of ["serial","parallel","direct"]) {
    for (const a of ["allow","block","throw"]) for (const b of ["allow","block","throw"]) {
      await piCase(route,[a,b]); piCases++;
    }
    await piCase(route,["block"],true); piCases++;
  }
  await piCase("parallel",["allow","block"],false,true); piCases++;
  for (const mode of ["parallel","exclusive"]) {
    for (const a of ["allow","deny","guard","throw","rejected","allowed-once"]) for (const b of ["allow","deny","guard","throw","rejected","allowed-once"]) {
      await dshCase(mode,[a,b]); dshCases++;
    }
  }
  fs.writeFileSync(path.join(work,"BodyObservations.lean"),observations.join("\n")+"\n");
  console.log("Body entry agreed with the projection: Pi " + piCases + " cases, DSH " + dshCases + " cases.");
})().catch(e => {console.error(e); process.exitCode = 1;});
