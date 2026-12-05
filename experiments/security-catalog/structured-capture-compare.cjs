// Replay result orders against a real child attachment. Exec identities and
// transport tokens are distinct symbols; all calls deliberately reuse one public ID.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal} = require("./oracle.cjs");
function moduleBody(src,names,bindings={}) {
  const body=file(src).statements.map(n=>n.getText()).filter(s=>!s.startsWith("import ") && !s.startsWith("export {")).join("\n");
  return load(body,"({"+names.join(",")+"})",bindings);
}
const values=moduleBody("util/values/src/index.ts",["isJsonValue","assertNever","snapshotJsonValue","deepFreeze"]);
const schema=moduleBody("core/tools/src/json-schema.ts",["validateJsonSchemaValue"],{...values,HarnessError:Error});
const pipeline=file("core/tools/src/pipeline.ts");
const helpers=["toolErrorResult","toolErrorMessage","errorInfo","materializePresentation","createExecutionToken"];
const HarnessError=load(file("util/error/src/index.ts").statements.find(n=>n.name?.text==="HarnessError").getText(),"HarnessError");
const native=load(declarations(pipeline,helpers),"({"+helpers.join(",")+"})",{...values,HarnessError});
const Pipeline=methods(pipeline,["finish","applyFinalContent","materializeFinalResult","notifyResult"],
  {...native,...values,scopeTarget:()=>({})});
const Events=methods(file("../vendor/cordis/src/events.ts"),["dispatch","_resolve"],{Context:{filter:Symbol()}});
const manager=file("subagent/subagent/src/manager.ts");
const readyNode=only(manager,n=>ts.isCallExpression(n) && n.expression.getText()==="attachStructuredRuntime").arguments[2];
const ready=load("const ready = (child) => ("+readyNode.getText()+")","ready");
const structured=file("subagent/subagent/src/structured.ts");
const attach=load(declarations(structured,["STRUCTURED_OUTPUT_TOOL","STRUCTURED_OUTPUT_INSTRUCTION","attachStructuredRuntime"]),
  "attachStructuredRuntime",{...schema,SubagentError:Error,ToolArgsError:Error});
const activation=file("subagent/subagent/src/activation.ts");
const requireLocalActivation=load(declarations(activation,["requireLocalActivation"]),"requireLocalActivation",{SubagentError:Error});
const Manager=methods(manager,["deliver"],{requireLocalActivation,SubagentError:Error});
const captureLocalResult=load(declarations(activation,["captureLocalResult"]),"captureLocalResult",{
  finalAssistantOutput:()=>[],epochStopReason:events=>events[0]
});
const check=oracle(out,"StructuredCaptureObservations","StructuredCapture",[
  "open StructuredCapture",
  "private def parent (k : Nat) : Option Nat := if k = 0 then none else some (if k = 3 then 8 else 7)",
  `private def view (xs : List (Event Nat)) (stop : String) :=
    let s := xs.foldl (step parent) {}
    let result := finish s stop
    #[toString (accepts s),toString (dgAbstains s.captured.isSome s.pending.isSome),
      (result.2.map toString).getD "absent",result.1]`
]);
const sub=(k,v,valid=true,stepEmpty=true,turnEmpty=true)=>({tag:"submit",k,v,valid,stepEmpty,turnEmpty});
const inner=(k,failed=false)=>({tag:"inner",k,failed});
const outer=(k,failed=false)=>({tag:"outer",k,failed});
const term=e=>e.tag==="submit" ? [".submit",e.k,e.v,e.valid,e.stepEmpty,e.turnEmpty].join(" ") :
  ["."+e.tag,e.k,e.failed].join(" ");
const settlement=require("./child-settlement-compare.cjs")(compiler,dsh,out);
const plans=[
  [sub(0,12,false),sub(0,13,true,false),sub(0,14,true,true,false),inner(0),sub(0,11),inner(0),inner(0,true),sub(2,3),inner(2),outer(7)],
  [sub(1,1),inner(2),outer(7),inner(1),inner(1,true),outer(8),outer(7,true),outer(7),sub(0,2),inner(0)],
  [sub(1,5),sub(2,6),inner(2),inner(1),outer(7),outer(7,true)],
  [sub(3,3),inner(3),sub(0,7),inner(0),outer(8),outer(7)],
  [sub(1,3),sub(1,1),inner(1,true),inner(1),sub(3,8),inner(3),outer(7,true),outer(8)],
  [inner(0),outer(8),sub(1,1),sub(3,3),inner(1),inner(3),outer(8),outer(7)],
  [sub(2,2),inner(2,true),sub(0,0),inner(0,true),inner(0),outer(7)]
];
async function compare(plan) {
  const keys=Array.from({length:9},()=>native.createExecutionToken());
  let conclusions=0;
  const execs=Array.from({length:4},(_,k)=>Object.freeze({name:"structured_output",callId:"duplicate",token:native.createExecutionToken(),
    parent:k===0 ? undefined : keys[k===3 ? 8 : 7],concludeTurn(){conclusions++;}}));
  const inbox={nextStep:[],nextTurn:[]}, child={inbox};
  let tool,guard,notify,stop,forwarded=[];
  const handle=attach({tools:{register:t=>{tool=t;},guard:g=>{guard=g;}},
    systemPrompt:{section(){},getSectionOrder(){return 0;}},on:(name,fn)=>{assert.equal(name,"tools/result");notify=fn;}},
    {type:"object",properties:{id:{type:"integer"}},required:["id"],additionalProperties:false},ready(child));
  const local={kind:"local",structured:handle,outputStart:0,handle:{agent:{
    session:{snapshotEvents:()=>[stop]},steer:()=>forwarded.push("steer"),followup:()=>forwarded.push("followup")}}};
  const events=new Events(), finalizers=new WeakMap(), warnings=[];
  let seen;
  events._hooks={"tools/result":[
    {global:true,callback:()=>{throw Error("other observer");}},
    {global:true,callback:(exec,final)=>{assert.ok(Object.isFrozen(exec) && Object.isFrozen(final));seen=final;notify(exec,final);}}
  ]};
  const slot=Object.assign(new Pipeline(),{ctx:{events,logger:{warn:msg=>warnings.push(msg)}},contentFinalizers:finalizers});
  const history=[];
  function observe() {
    for (stop of ["completed","aborted","error"]) {
      const result=captureLocalResult(local);
      assert.equal(Object.hasOwn(result,"structured"),handle.captured()!==undefined);
      if (handle.captured()) assert.strictEqual(result.structured,handle.captured().value);
      check.observe("view ["+history.join(",")+"] "+literal(stop),[
        String(handle.acceptsInput()),String(guard({name:"read"})===undefined),
        Object.hasOwn(result,"structured") ? String(result.structured.id) : "absent",result.stopReason]);
    }
    for (const delivery of ["steer","followup"]) {
      forwarded=[];
      if (handle.acceptsInput()) {
        new Manager().deliver(local,{},delivery);
        assert.deepEqual(forwarded,[delivery]);
      } else {
        assert.throws(()=>new Manager().deliver(local,{},delivery),/message was not accepted/);
        assert.deepEqual(forwarded,[]);
      }
    }
  }
  observe();
  for (const e of plan) {
    if (e.tag==="submit") {
      inbox.nextStep=e.stepEmpty ? [] : [{}];
      inbox.nextTurn=e.turnEmpty ? [] : [{}];
      const before=conclusions;
      const invoke=()=>tool.execute({id:e.valid ? e.v : "invalid"},execs[e.k]);
      if (e.valid && e.stepEmpty && e.turnEmpty) {
        await invoke();
        assert.equal(conclusions,before+1);
      } else {
        assert.throws(invoke);
        assert.equal(conclusions,before);
      }
    } else {
      const exec=e.tag==="inner" ? execs[e.k] : {name:"run_code",callId:"duplicate",token:keys[e.k]};
      if (e.failed) finalizers.set(exec,()=>{throw Error("final content failed");});
      else finalizers.delete(exec);
      seen=undefined;
      const count=warnings.length;
      const final=slot.finish(exec,{content:[],value:true});
      assert.strictEqual(seen,final);
      assert.equal(final.isError,e.failed);
      assert.equal(warnings.length,count+1);
    }
    history.push(term(e)); observe();
  }
  await settlement.inspect(handle,history);
}
(async()=>{
  for (const plan of plans) await compare(plan);
  settlement.finish();
  console.log("Recorded "+check.write()+" native structured child capture observations from "+plans.length+" histories.");
})().catch(e=>{console.error(e);process.exitCode=1;});
