// Run a real dispatch -> complete -> tools/result path on an in-memory tool.
// Each scenario controls only the tool, hooks and signal timing.
module.exports = async function compare({out, Slot, defineTool, HarnessError}) {
  const fs = require("node:fs");
  const path = require("node:path");
  const assert = require("node:assert/strict");
  const q = JSON.stringify;
  const json = v => "(json " + q(q(v)) + ")";
  const lines = ["import DispatchReport", "open HarnessSecurity DispatchReport ToolCompletion Lean",
    "private def json (s : String) := (Json.parse s).toOption.getD .null",
    "private def env (block failFinal : Bool) : ToolCompletion.Environment := ⟨fun _ => .ok none," +
    "fun _ => .ok (if block then .block [textBlock \"policy\"] none [] else .accept .keep [])," +
    "fun _ => .error ⟨\"unused\",none⟩, fun _ => if failFinal then .error ⟨\"finalizer\",none⟩ else .ok none⟩"];
  let calls = 0, bodies = 0;
  async function run(route, timing, kind, block = false, failFinal = false) {
    const caller = new AbortController(), wrapper = new AbortController();
    const state = {callerSignal:caller.signal, bodyInvoked:false};
    const exec = {name:"local", callId:String(calls), token:Symbol(), arguments:{}, signal:caller.signal};
    const error = kind === "classified" ? new HarnessError("fixture","LOCAL")
      : kind === "stringReason" ? "fixture"
      : kind === "namedObject" ? {name:"AbortError",message:"fixture"} : new Error("fixture");
    if (kind === "abortName") error.name = "AbortError";
    const reason = ["same","classified","stringReason"].includes(kind) ? error : new Error("other");
    function fire() {
      if (timing === "caller") caller.abort(reason);
      if (timing === "wrapper") wrapper.abort(reason);
    }
    let entered = 0, post = 0, observed;
    const tool = defineTool({name:"local", description:"fixture", parameters:{},
      output:{schema:{type:"string"}, render:()=>[{type:"text",text:"ok"}]},
      execute:async () => { entered++; if (route === "body") { fire(); throw error; } return "ok"; }});
    const slot = Object.assign(new Slot(), {
      resolveExecution:()=>tool, canonicalResults:new WeakMap(), concludingExecutions:new WeakSet(),
      cancellationStates:new WeakMap([[exec,state]]), deferredContexts:new WeakMap([[exec,[]]]),
      contentProjectors:new WeakMap(), contentFinalizers:new WeakMap()
    });
    if (failFinal) slot.contentFinalizers.set(exec,()=>{ throw Error("finalizer"); });
    const authored = {isError:true,error:{message:"wrapper result"},content:[{type:"text",text:"report"}]};
    slot.ctx = {
      events:{dispatch:(_mode,args)=>{assert.equal(args[1],"tools/result");return [(_ctx,r)=>{observed=r;}];}},
      waterfall:async (_scope,event,_ctx,next)=>{
        if (event === "tools/post-execute") { post++; return block ? {kind:"block",feedback:[{type:"text",text:"policy"}]} : {kind:"accept"}; }
        assert.equal(event,"tools/execute");
        exec.signal=wrapper.signal;
        if (route === "body") return next();
        if (route === "after") assert.equal((await next()).isError,false);
        fire();
        if (route === "returned") return authored;
        if (route === "success") return {value:"ok"};
        throw error;
      }
    };
    const outcome = await slot.dispatch(exec);
    const c = timing === "caller";
    if (timing === "late") caller.abort(reason);
    const final = await slot.complete(exec,outcome);
    const started = ["body","after"].includes(route);
    assert.equal(entered,Number(started));
    assert.equal(state.bodyInvoked,started);
    assert.equal(post,Number(outcome.kind === "post-result"));
    assert.equal(observed,final);
    const classified = kind === "classified";
    const same = (route === "body" ? c || timing === "wrapper" : c) && reason === error;
    const info = classified ? "(some "+json({name:"HarnessError",code:"LOCAL"})+")" : "none";
    const e = "(⟨⟨\"fixture\","+info+"⟩,"+[classified,same,error instanceof Error,kind==="abortName" || kind==="namedObject"].join(",")+"⟩ : Raised)";
    let around = "(.raised "+e+")";
    if (route === "body") {
      const events = c || timing === "wrapper" ? '["fired"]' : "[]";
      around = "(.returned (nativeAfter (none : Option String) (.replaced none) "+events+" "+e+"))";
    } else if (route === "returned") around = "(.returned (decode "+json(authored)+"))";
    else if (route === "success") around = "(.returned (decode "+json({value:"ok",isError:false,content:[{type:"text",text:"ok"}]})+"))";
    const call = [c,started,around].join(" ");
    lines.push("#guard (dispatch "+call+").1 == "+(outcome.kind==="post-result"));
    lines.push("#guard pack (dispatch "+call+").2 == "+json(outcome.result));
    lines.push("#guard pack (finishReport (env "+block+" "+failFinal+") "+[c,caller.signal.aborted,started,around].join(" ")+") == "+json(observed));
    calls++; bodies+=entered;
  }
  for (const route of ["body","before","after"])
    for (const timing of ["caller","wrapper","none"])
      for (const kind of ["ordinary","same","abortName","classified"]) await run(route,timing,kind);
  for (const route of ["body","before","after"]) for (const kind of ["stringReason","namedObject"]) await run(route,"caller",kind);
  for (const route of ["returned","success"]) for (const timing of ["caller","late","wrapper","none"]) await run(route,timing,"ordinary");
  for (const route of ["body","before","after"]) {
    await run(route,"caller","same",true);
    await run(route,"caller","same",false,true);
  }
  fs.writeFileSync(path.join(out,"DispatchReportObservations.lean"),lines.join("\n")+"\n");
  console.log("DSH dispatch reports:",calls,"calls,",bodies,"tool entries,",calls*3,"checks");
};
