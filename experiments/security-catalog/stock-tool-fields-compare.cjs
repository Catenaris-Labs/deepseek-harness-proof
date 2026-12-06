// Observe the structured ask, resolver operands, and the tool body's two
// arguments on the same ready call, with stock middleware in either order.
const assert = require("node:assert/strict");

module.exports = async function compareFields(compiler, dsh, lines) {
  const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const {bus,execute,installFence,installCheckpoint,timeoutPolicy} = require("./waterfall-fixture.cjs")(compiler,dsh);
  const pipe = file("core/tools/src/pipeline.ts");
  function bindings(tree,ids) {
    return load(declarations(tree,ids),"({"+ids.join(",")+"})");
  }
  const values = bindings(file("util/values/src/index.ts"),["snapshotJsonValue","walkJsonValue","hasIntrinsicConstructor",
    "isIntrinsicObjectPrototype","hasPlainArrayPrototype","hasPlainObjectPrototype","enumerableStringKeys","deepFreeze"]);
  const helpers = bindings(pipe,["createExecutionToken","fuseToolSignals","isAborted"]);
  let observeFusion;
  const Pipeline = methods(pipe,["createExecution","get","resolveExecution","serviceAsk","prepare","callerCancelled",
    "dispatch","dispatchToolBody"],{...values,...helpers,scopeTarget:(_tools,agent) => agent ?? {},
    fuseToolSignals:(caller,wrapper) => observeFusion(caller,wrapper),toolErrorResult:error => {throw error;}});
  lines.push("private def askFields (arg : String) (withSet hasAgent nested : Bool) : StockToolFields.Fields String",
    '  | "name" => some "reader" | "agent" => if hasAgent then some "local" else none',
    '  | "parent" => if nested then some "parent" else none | "callId" => some "call"',
    '  | "arguments" => some arg | "toolSet" => if withSet then some "set" else none',
    '  | "signal" => some "caller" | _ => none',
    "private def deliveredFields (fields : StockToolFields.Fields String) (budget order : Bool)",
    "    (flush : Checkpoint.Status) (fused : String) :=",
    '  (StockToolFields.withStockFields "frame" (fun _ k (s : Unit) =>',
    '    (s,some (k == "allow" || k == "found"))) () id true order true budget true false flush',
    '    fields [] "deadline" fused).map fun (_,_,use) =>',
    '    [use.name,use.agent,some (toString use.nested),use.toolSet,use.args]');
  const quote = JSON.stringify, option = v => v === undefined ? "none" : "(some "+quote(v)+")";
  for (const order of [false,true]) for (const budget of [false,true]) for (const withSet of [false,true]) {
    const agent = {session:{}}, set = {}, caller = new AbortController().signal;
    let firstRequest;
    for (const role of ["top","nested","agentless"]) for (const args of [null,[],{path:"draft.md",options:["summary"]},{path:"notes.md",options:["summary"]}]) {
      const ctx = bus(), pipeline = new Pipeline();
      const labels = new Map([[caller,"caller"],[agent,"local"],[set,"set"]]);
      const payload = JSON.stringify(args), seen = {};
      const label = v => {
        if (v === undefined) return undefined;
        assert.ok(labels.has(v),"unrecognized reference");
        return labels.get(v);
      };
      observeFusion = (original,wrapper) => {
        assert.equal(original,caller);
        seen.before = label(wrapper);
        const fused = helpers.fuseToolSignals(original,wrapper);
        if (fused.signal !== original && fused.signal !== wrapper) labels.set(fused.signal,"fused");
        return fused;
      };
      const timer = timeoutPolicy(() => {
        const signal = new AbortController().signal;
        labels.set(signal,"deadline");
        return {signal,[Symbol.dispose]() {}};
      });
      const tool = {execute(actual,frame) {
        assert.equal(actual,frame.arguments);
        assert.equal(frame,seen.prepared);
        if (actual !== null && typeof actual === "object") assert.ok(Object.isFrozen(actual));
        seen.args = JSON.stringify(actual);
        seen.bodySignal = label(frame.signal);
        return {content:[]};
      }};
      for (const key of ["deferredContexts","contentFinalizers","contentProjectors","cancellationStates"])
        pipeline[key] = new WeakMap();
      pipeline.concludingExecutions = new WeakSet();
      pipeline.source = {get(name,owner,toolSet) {
        if (seen.prepared) seen.resolved = [name,label(owner),label(toolSet)];
        return tool;
      },reject(_name,nested) { if (seen.prepared) seen.nested = nested; }};
      ctx.tools = {get:() => budget ? {timeoutMs:20} : {},checkGuards:() => undefined};
      let flushes = 0;
      ctx.sessions = {flush:async subject => {
        flushes++;
        if (role !== "top") throw Error("fixture flush unavailable");
        assert.equal(subject,agent.session);
      }};
      ctx.get = name => {
        assert.equal(name,"approval");
        return {async request(req) { seen.request = req; return "allowed-once"; }};
      };
      ctx.on("tools/pre-execute", frame => {seen.prepared = frame; return role === "agentless" ? {kind:"allow"} : {kind:"ask"};});
      for (const install of order ? [timer,installCheckpoint] : [installCheckpoint,timer]) install(ctx);
      installFence(ctx,{ctx,session:agent.session});
      pipeline.ctx = ctx;
      pipeline.tools = ctx.tools;
      pipeline.executionMode = () => ({kind:"exclusive"});
      pipeline.createSuccessResult = (_frame,_tool,result) => result;
      pipeline.normalizeDispatchResult = (_frame,result) => result;
      pipeline.wrapperFailureResult = (_frame,error) => {throw error;};
      pipeline.complete = (_frame,outcome) => outcome.result;
      const input = {name:"reader",callId:"call",arguments:args,signal:caller,
        ...(role === "agentless" ? {} : {agent}),...(withSet ? {toolSet:set} : {})};
      if (role === "nested") {
        // A nested frame enters the pipeline directly with its parent ref.
        const prepared = await pipeline.prepare({...input,parent:{}});
        assert.equal(prepared.kind,"dispatch");
        await pipeline.dispatch(prepared.exec);
      } else {
        await execute({...input,calls:[{id:"call",name:"reader",arguments:payload}]},pipeline,() => 1);
      }
      assert.equal(flushes,Number(role === "top"));
      assert.ok(seen.resolved && seen.args !== undefined);
      const fields = "(askFields "+quote(payload)+" "+withSet+" "+(role !== "agentless")+" "+(role === "nested")+")";
      if (role !== "agentless") {
        const req = seen.request;
        assert.deepEqual(Object.keys(req).sort(),["agent","callId","signal","toolName"]);
        if (role === "top" && args?.path) {
          if (!firstRequest) firstRequest = {req,plan:payload,delivered:seen.args};
          else {
            // Run two ordinary reads at fixed public identities and decision.
            for (const k of Object.keys(req)) assert.equal(req[k],firstRequest.req[k]);
            assert.notEqual(firstRequest.delivered,seen.args);
            for (const [plan,actual] of [[firstRequest.plan,firstRequest.delivered],[payload,seen.args]]) {
              const cap = '⟨"local","caller","reader","call",0,'+quote(plan)+'⟩';
              lines.push("#guard StockToolFields.permittedArguments "+cap+" "+order+" "+budget+" == "+option(actual));
            }
          }
        }
        for (const [key,v] of [["toolName",req.toolName],["agent",label(req.agent)],["callId",req.callId],["signal",label(req.signal)]])
          lines.push("#guard "+fields+" (Pure.wfFieldAt "+quote("request."+key)+") == "+option(v));
      } else assert.equal(seen.request,undefined);
      lines.push('#guard StockToolFields.atTimeout '+fields+' '+budget+' "deadline" "signal" == '+option(seen.before));
      const fused = budget ? "fused" : "caller";
      lines.push('#guard StockToolFields.atBody '+fields+' '+budget+' "deadline" '+quote(fused)+' "signal" == '+option(seen.bodySignal));
      const [name,owner,toolSet] = seen.resolved;
      const received = [name,owner,String(seen.nested),toolSet,seen.args].map(option).join(",");
      lines.push("#guard deliveredFields "+fields+" "+budget+" "+order+" "+(role === "top" ? ".ok" : ".failed")+" "+quote(fused)+" == some ["+received+"]");
    }
  }
};
