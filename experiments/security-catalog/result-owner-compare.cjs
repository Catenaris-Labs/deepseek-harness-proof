// The same public tool name and call ID are used throughout. Mint the tokens
// in createExecution and let the original methods own all WeakMap writes.
module.exports = async function compare({out,Slot,defineTool,errors,validate}) {
  const assert = require("node:assert/strict");
  const fs = require("node:fs");
  const path = require("node:path");
  const q = JSON.stringify;
  const json = v => "(json " + q(q(v)) + ")";
  const lines = ["import ResultOwner", "open HarnessSecurity ToolCompletion DispatchReport ResultOwner Lean",
    "private def json (s : String) := (Json.parse s).toOption.getD .null",
    'private def hooks : ToolCompletion.Environment := ⟨fun _ => .ok none, fun _ => .ok (.accept .keep []), fun _ => .error ⟨"unused",none⟩, fun _ => .ok none⟩'];
  const context = text => ({role:"user",content:[{type:"text",text}]});
  let calls = 0, reused = 0, lookups = 0;
  async function run(identity, form, mode, add, cancel) {
    let renders = 0, lookup = 0, reported, post = 0;
    const same = identity === "own" || identity === "ownCopy";
    const spec = defineTool({name:"local",description:"fixture",parameters:{},
      output:{schema:{type:"string"},render:(args,value)=>{
        renders++; return [{type:"text",text:args.label+" "+value}];
      },presentationMeta:args=>({label:args.label})},execute:async()=>"unused"});
    const controller = new AbortController();
    const slot = Object.assign(new Slot(), {
      get:()=>spec, source:{}, resolveExecution:()=>{lookup++;return spec;},
      canonicalResults:new WeakMap(),concludingExecutions:new WeakSet(),deferredContexts:new WeakMap(),
      contentProjectors:new WeakMap(),contentFinalizers:new WeakMap(),cancellationStates:new WeakMap()
    });
    const mint = label => {
      const stage = slot.createExecution({callId:"shared",name:"local",signal:controller.signal,arguments:{label}});
      assert.equal(stage.kind,"ready");
      return stage.exec;
    };
    const previous = mint("previous"), other = mint("other"), current = same ? previous : mint("current");
    assert.notEqual(previous.token,other.token);
    if (!same) assert.notEqual(previous.token,current.token);
    previous.concludeTurn();
    const ctx = [context("attached")];
    const authored = form === "error" ? {isError:true,error:{message:"fixture error"},meta:{label:"wrapper"},
      content:[{type:"text",text:"failure"}],additionalContexts:ctx} : {value:"value",additionalContexts:ctx};
    const original = slot.normalizeDispatchResult(previous,authored);
    slot.normalizeDispatchResult(other,{value:"separate"});
    let input = original;
    if (identity === "copy" || identity === "ownCopy") input = structuredClone(original);
    if (identity === "fresh") input = {...authored,content:[{type:"text",text:"wrapper"}],meta:{label:"wrapper"}};
    if (identity === "fresh" && form === "success") input.isError = false;
    // The record view admits success fields in canonical shape. Bare wrapper
    // returns are also covered by the preceding normalizeDispatchResult call.
    if (add) current.deferContext(context("deferred"));
    const schema = mode === "reject" ? {type:"number"} : {type:"string"};
    const selected = mode === "reject" ? defineTool({name:"local",description:"number",parameters:{},
      output:{schema,render:()=>[]},execute:async()=>0}) : spec;
    lookup=0; renders=0;
    slot.resolveExecution=()=>{lookup++;return mode === "missing" ? undefined : selected;};
    slot.ctx={events:{dispatch:(_mode,args)=>{assert.equal(args[1],"tools/result");return [(_e,r)=>{reported=r;}];}},
      waterfall:async(_scope,event)=>{
        if (event === "tools/post-execute") {post++;return {kind:"accept"};}
        assert.equal(event,"tools/execute"); if (cancel) controller.abort(); return input;
      }};
    let reusedObject = false, inNormalize = false, normalizedResult;
    const writes = [];
    const mark = slot.markCanonical.bind(slot);
    slot.markCanonical=(exec,r)=>{
      if (inNormalize) writes.push(r);
      return mark(exec,r);
    };
    const normalize = slot.normalizeDispatchResult.bind(slot);
    slot.normalizeDispatchResult=(exec,r)=>{
      inNormalize=true;
      let result;
      try { result=normalize(exec,r); } finally { inNormalize=false; }
      normalizedResult=result;
      reusedObject=result===r;
      assert.equal(slot.canonicalResults.get(result),exec.token);
      return result;
    };
    const dispatch = await slot.dispatch(current);
    const completed = await slot.complete(current,dispatch);
    assert.equal(reported,completed);
    assert.equal(post,Number(dispatch.kind === "post-result"));
    assert.equal(slot.cancellationStates.get(current).bodyInvoked,false);
    const mem="[(2,2),(0,0)]", object=["copy","ownCopy","fresh"].includes(identity)?1:0, token=same?0:1;
    const record="(decode "+json(input)+")";
    const tag = reusedObject ? "reuse" : lookup ? "validate" : "error";
    assert.equal(lookup,Number(tag==="validate"));
    assert.equal(renders,Number(tag==="validate" && mode==="ok"));
    lines.push("#guard route "+[mem,object,token,record].join(" ")+" == "+q(tag));
    const label=same?"previous":"current";
    let contract="(fun v => .ok ⟨v,⟨[textBlock "+q(label+" value")+"],some "+json({label})+","+same+"⟩⟩)";
    if (mode!=="ok") {
      const e=mode==="missing"?new errors.ToolNotFoundError("local"):new errors.ToolOutputError("local",validate(schema,"value","value"));
      contract="(fun _ => .error ⟨⟨"+q(e.message)+",some "+json({name:e.name,code:e.code})+"⟩,true,false,true,false⟩)";
    }
    const pending=add?"["+json(context("deferred"))+"]":"[]";
    const args=[mem,object,token,contract,record].join(" ");
    const identityOf = obj => obj === input ? object : obj === normalizedResult ? 4 : 3;
    assert.equal(new Set(writes).size,writes.length);
    const newest = writes.map(x=>"("+identityOf(x)+","+token+")").reverse();
    const key = normalizedResult === undefined ? "none" : "some "+identityOf(normalizedResult);
    const markTerm = ["("+mem+")",object,token,3,4,contract,record].join(" ");
    lines.push("#guard commit "+markTerm+" == ⟨["+newest.join(",")+"],"+key+"⟩");
    if (normalizedResult !== undefined) {
      const again = normalize(current,normalizedResult);
      assert.equal(again,normalizedResult);
      lines.push("#guard route ((commit "+markTerm+").writes ++ "+mem+") "+identityOf(again)+" "+token+" "+record+' == "reuse"');
    }
    const around="(withDeferred "+pending+" (normalized "+args+"))";
    lines.push("#guard pack (DispatchReport.dispatch "+cancel+" false "+around+").2 == "+json(dispatch.result));
    lines.push("#guard pack (ResultOwner.final "+args+" "+pending+" hooks "+cancel+" "+cancel+" false) == "+json(reported));
    calls++; reused+=Number(reusedObject); lookups+=lookup;
  }
  for (const identity of ["own","ownCopy","foreign","copy","fresh"]) for (const form of ["error","success"])
    for (const mode of ["ok","missing","reject"]) await run(identity,form,mode,true,false);
  for (const identity of ["own","ownCopy","foreign","copy","fresh"]) for (const form of ["error","success"])
    await run(identity,form,"ok",false,true);
  fs.writeFileSync(path.join(out,"ResultOwnerObservations.lean"),lines.join("\n")+"\n");
  console.log("DSH result ownership:",calls,"calls,",reused,"objects reused,",lookups,"current lookups,",lines.filter(line=>line.startsWith("#guard")).length,"checks");
};
