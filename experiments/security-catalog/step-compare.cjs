// The actual per-step set and native lookups use object identity. Distinct
// numeric labels in Lean denote separately allocated fixture objects.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods}=require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle}=require("./oracle.cjs");
const defs=["open StepAdmission"],checks=oracle(out,"StepObservations","StepAdmission",defs);
const api=file("core/tools/src/index.ts");
const Tools=methods(api,["resolve","view","executable"],{ToolActivationError:Error});
const Agent=methods(file("core/agent-loop/src/agent.ts"),["preStep"],{assembleContextFor:()=>({})});
const Native=methods(file("core/tools/src/pipeline.ts"),["get","resolveExecution"]);
const seen=new Set();
let runs=0;
async function scenario({condition="accept",change="same",stage="enter",early=false}) {
  const num=runs++, id="caseStep"+num, agent=new Agent(),other={},signal=new AbortController();
  const original={tag:1},second={tag:2},replacement={tag:3};
  const first={definition:original},last={definition:second};
  const global={tools:new Map([["first",first],["effect",last]])};
  const registry=new Tools();
  registry.layers={peek:()=>undefined,chainLayers:()=>[],global};
  const native=Object.assign(new Native(),{tools:registry,source:{}});
  const changeRegistration=()=>{
    if(change==="new-record")global.tools.set("effect",{...last});
    if(change==="new-definition")last.definition=replacement;
    if(change==="removed")global.tools.delete("effect");
  };
  if(condition!=="ordinary")last.when=async context=>{
    assert.equal(context.agent,agent);await Promise.resolve();
    if(change==="while-pending")global.tools.set("effect",{...last});
    if(condition==="throws")throw Error("fixture");
    if(condition==="abort")signal.abort();
    return condition!=="deny";
  };
  const enabled=condition==="throws"?"none":condition==="deny"?"(some false)":"(some true)";
  const setTerm="resolve "+early+" [⟨\"first\",⟨1,some 1⟩,false,none,false⟩,⟨\"effect\",⟨2,some 2⟩,"+
    (condition!=="ordinary")+","+enabled+","+(condition==="abort")+"⟩]";
  defs.push("private def "+id+" := "+setTerm);
  let captured;
  agent.phase={kind:"running",abort:signal};agent.inbox={claim:()=>[]};agent.model={current:()=>({})};
  agent.loopCtx={tools:registry,systemPrompt:{assemble:async ctx=>{captured=ctx.toolSet;if(stage==="error")throw Error("fixture assembly");return {};}}};
  agent.dispatch={waterfall:()=>({kind:stage==="reject"?"reject":"enter"})};
  if(early)signal.abort();
  let decision;
  try{decision=await agent.preStep("next-turn",{turn:1,step:1},new Map());}
  catch(e){assert.ok(early||["throws","abort"].includes(condition)||stage==="error",e);}
  checks.observe(id+".isSome",!!captured);
  if(!captured)return;
  if(stage==="enter")assert.equal(decision.toolSet,captured);
  changeRegistration();
  const closed=stage!=="enter";
  function compare(disposed,reader){
    const row=global.tools.get("effect");
    const regId=(row===last?2:3);
    const current="(fun k => if k = \"first\" then some ⟨1,some 1⟩ else "+
      (row?"some ⟨"+row.definition.tag+",some "+regId+"⟩":"none")+")";
    const term="(StepAdmission.view "+disposed+" 0 "+(reader===agent?0:1)+" "+current+" ("+id+".getD []))";
    const view=captured.view(reader);
    checks.observe("("+term+".map (·.name)).toArray",[...view.keys()]);
    const actual=native.resolveExecution("effect",reader,false,captured);
    checks.observe("("+term+".filter (fun c => c.name == \"effect\") |>.map (·.identity.definition) |>.toArray)",actual?[actual.tag]:[]);
  }
  compare(closed,agent);compare(closed,other);captured.dispose();compare(true,agent);
  seen.add(change);
}
(async()=>{
  for(const condition of ["ordinary","deny","accept"])for(const change of ["same","new-record","new-definition","removed","while-pending"])
    await scenario({condition,change});
  for(const condition of ["throws","abort"])await scenario({condition});
  for(const stage of ["reject","error"])await scenario({stage});
  await scenario({early:true});
  assert.equal(seen.size,5);
  console.log("Recorded "+checks.write()+" step admission observations in "+runs+" source executions.");
})().catch(e=>{console.error(e);process.exitCode=1;});
