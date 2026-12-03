// Run the pinned scheduler and Session together. The driver supplies only timing,
// input blocks and tool outcomes. Source seqs are read exclusively from Session.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const deepFreeze=load(declarations(file("util/values/src/index.ts"),["deepFreeze"]),"deepFreeze");
const createToolResultMessage=load(declarations(file("llm/llm/src/message.ts"),["createMessage","createToolResultMessage"]),
    "createToolResultMessage",{deepFreeze,brandString:value=>value,randomUUID:require("node:crypto").randomUUID});
const {execute} = require("./waterfall-fixture.cjs")(compiler,dsh,createToolResultMessage);
const {Session,attachments} = require("./journal-session.cjs")(compiler,dsh);
const {oracle,literal} = require("./oracle.cjs");
const check = oracle(out,"SlotReferenceObservations","SlotReferences",[
  "open SlotReferences",
  'private def fixturePlan (_ : Nat) : List Block := [⟨"repeat","tool","{}"⟩,⟨"repeat","tool","{}"⟩,⟨"repeat","tool","[]"⟩]',
  'private def wire : Row String → Array String | .other => #["other"] | .call _ b => #[srCallTag,b.id,b.name,b.raw] | .result _ b v refs => #[srResultTag,b.id,v] ++ (refs.map (fun ref => (ref.map toString).getD "missing")).toArray',
  'private def finish (v : String) : Option String := some ("final(" ++ v ++ ")")',
  'private def trace (logging : Bool) (actions : List (Action String)) := ((run fixturePlan logging (initial 1) actions).log.map wire).toArray',
  "set_option maxRecDepth 12000", "set_option maxHeartbeats 2000000"
]);
const calls = ["{}","{}","[]"].map(args=>({id:"repeat",name:"tool",arguments:args}));
const tick = ()=>new Promise(resolve=>setImmediate(resolve));
const content = text=>[{type:"text",text}];
function fixture(logging,failWrite=false) {
  const session = Session.fromRestore("session",[],{id:"session",version:2,createdAt:0,cwd:"/fixture",isSeeded:false},0,"detached");
  attachments.set(session,{announcement:"complete",emitCtx:{},carrier:{}});
  const actions = [];
  const agent = {session:{append(tag,...args) {
    if (failWrite && tag==="tool/result") throw Error("fixture append interrupted");
    return session.append(tag,...args);
  }}};
  function observe() {
    const rows = session.log.map((e,i)=>{
      assert.equal(e.seq,i);
      if (e.type==="tool/call") return [e.type,e.data.callId,e.data.name,e.data.arguments];
      if (e.type==="tool/result") {
        const m=e.data.message;
        assert.equal(m.source.callId,m.toolCallId);
        return [e.type,m.toolCallId,m.content[0].text,...e.sourceEventSeqs.map(String)];
      }
      return ["other"];
    });
    check.observe("trace "+logging+" ["+actions.join(",")+"]",rows);
  }
  function input(signal) { return {calls,signal,agent,...(logging ? {log:{turn:1,step:1}} : {})}; }
  function foreign() { session.append("session/title",{title:"unrelated"}); actions.push(".foreign"); }
  return {actions,observe,input,foreign};
}
const raw=(g,i)=>"raw-"+g+"-"+i;
const position=(g,i)=>"("+g+","+i+")";
function complete(_exec,slot) {
  return {content:content("final("+slot.result.content[0].text+")"),isError:false};
}
async function overlapping(order,logging) {
  const f=fixture(logging), pending=[[],[]], batches=[];
  f.observe();
  for (let g=0;g<2;g++) {
    let next=0;
    batches.push(execute(f.input(new AbortController().signal),{
      executionMode:()=>({kind:"parallel"}),prepare:async exec=>({kind:"dispatch",exec}),
      dispatch(exec) {
        const i=next++;
        assert.deepEqual(exec.arguments,JSON.parse(calls[i].arguments));
        return new Promise(resolve=>{pending[g][i]=()=>resolve({result:{content:content(raw(g,i)),isError:false}});});
      },complete
    },()=>3));
    await tick();
    assert.equal(next,3);
    for (let i=0;i<3;i++) f.actions.push(".beginSlot "+position(g,i));
    f.observe();
  }
  for (const n of order) {
    const g=Math.floor(n/3),i=n%3;
    f.foreign(); f.observe();
    pending[g][i](); await tick();
    f.actions.push(".settle "+position(g,i)+" "+literal(raw(g,i)));
    for (let j=0;j<3;j++) f.actions.push(".commit "+g+" finish");
    f.observe();
  }
  await Promise.all(batches);
}
async function immediate(kind,logging,failure) {
  const f=fixture(logging,failure==="append"), controller=new AbortController();
  if (kind==="skip") controller.abort();
  let next=0;
  const run=execute(f.input(controller.signal),{
    executionMode:()=>({kind:"parallel"}),
    prepare:async exec=>({kind,exec,result:{content:content(raw(0,next++)),isError:false}}),
    complete(exec,slot) {
      if (failure==="completion") throw Error("fixture completion interrupted");
      return complete(exec,slot);
    }
  },()=>3);
  if (failure) await assert.rejects(run); else await run;
  for (let i=0;i<(failure?1:3);i++) {
    if (kind==="skip") f.actions.push(".skip "+position(0,i)+' "Error: tool call aborted before dispatch" '+!failure);
    else f.actions.push(".beginSlot "+position(0,i),".settle "+position(0,i)+" "+literal(raw(0,i)),
      ".commit 0 "+(failure?"(fun _ => none)":"finish"));
  }
  f.observe();
}
(async()=>{
  for (const logging of [true,false]) {
    for (const order of [[2,4,1,3,0,5],[0,3,1,4,2,5],[5,4,3,2,1,0]]) await overlapping(order,logging);
    for (const kind of ["skip","final-result","post-result"]) await immediate(kind,logging);
  }
  for (const kind of ["skip","final-result"]) await immediate(kind,true,"append");
  await immediate("post-result",true,"completion");
  console.log("Recorded "+check.write()+" batch source-reference observations.");
})().catch(error=>{console.error(error);process.exitCode=1;});
