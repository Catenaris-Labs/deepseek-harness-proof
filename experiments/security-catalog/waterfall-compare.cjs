const assert=require("node:assert/strict");
const {literal,oracle}=require("./oracle.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const {bus,filter,execute,installCheckpoint,installTimeout,failedDeadline,installFence}=require("./waterfall-fixture.cjs")(compiler,dsh);
const defs=["open Waterfall",
  'private def render : Event → String | .listener s => "listener:" ++ s | .inner => "inner" | .repeated => wfRepeatMessage | .absent => "absent"'];
const check=oracle(out,"WaterfallObservations","Waterfall",defs);
const list=(items,encode=String)=>"["+items.map(encode).join(",")+"]";
const hook=h=>"⟨"+literal(h.name)+","+h.global+","+h.accepts+"⟩";
let cases=0;

async function compareChain(hooks,scoped,requests) {
  const ctx=bus(),closures=[],events=[];
  const carrier=scoped?{[filter]:h=>h.accepts}:{};
  const payload=Object.freeze({name:"in-memory"});
  for(const h of hooks)ctx.on("tools/execute",function(data,next){
    assert.equal(this,carrier);assert.equal(data,payload);
    events.push("listener:"+h.name);closures.push(next);
  },{ctx:h,global:h.global});
  ctx.waterfall(carrier,"tools/execute",payload,()=>events.push("inner"));
  const chain="(selected "+scoped+" "+list(hooks,hook)+")";
  const visited=[];
  async function attempt(i) {
    visited.push(i);
    const fn=closures[i];
    if(!fn) events.push("absent");
    else try { fn(); } catch(e) { events.push(e.message); }
  }
  for (const group of requests) {
    // All closures for this turn run as microtasks, including overlapping
    // requests on one next. The source checks the flag synchronously.
    await Promise.all(group.map(i=>Promise.resolve().then(()=>attempt(i))));
  }
  const observed="(run "+chain+" "+list(visited)+").2";
  check.observe("("+observed+".map render).toArray",events);
  check.observe("innerCount "+observed,events.filter(x=>x==="inner").length);
  cases++;
}

// Nested before-return calls and a throwing inner preserve each activation's
// own flag, including when every registration points to the same JS function.
function compareNested(throws) {
  const ctx=bus(),events=[];
  function sameListener(_,next) {
    events.push("listener:shared");
    try { next(); } catch(e) { assert.equal(e.message,"inner failure"); }
    try { next(); } catch(e) { events.push(e.message); }
  }
  for(let n=0;n<3;n++)ctx.on("tools/execute",sameListener);
  ctx.waterfall({},"tools/execute",{},()=>{
    events.push("inner");
    if(throws)throw Error("inner failure");
  });
  const term='(run ["shared","shared","shared"] [0,1,2,2,1,0]).2';
  check.observe("("+term+".map render).toArray",events);
  check.observe("innerCount "+term,events.filter(e=>e==="inner").length);
  cases++;
}

async function compareBundled({budget,flush,abort,nested,kind,timeoutFirst,fault}) {
  const ctx=bus(),controller=new AbortController(),agent={session:{}},calls=[],lookups=[];
  const frame={agent,signal:controller.signal,name:"test",...(nested?{parent:{}}:{})};
  ctx.tools={get(){lookups.push(true);if(fault==="lookup")throw Error("fixture lookup");return budget?{timeoutMs:50}:{};}};
  ctx.sessions={flush:async()=>{calls.push("flush");if(abort)controller.abort();if(!flush)throw Error("fixture flush");}};
  const timer=fault==="deadline"?failedDeadline:installTimeout;
  for(const install of (timeoutFirst?[timer,installCheckpoint]:[installCheckpoint,timer]))install(ctx);
  installFence(ctx,{ctx,session:agent.session});
  const result={content:[]};
  await execute({calls:[{id:"c",name:"test",arguments:"{}"}],signal:controller.signal,agent},{
    executionMode:()=>({kind:"exclusive"}),
    prepare:async()=>({kind,exec:frame,result}),
    dispatch:async exec=>{
      try {await ctx.waterfall({},"tools/execute",exec,()=>{calls.push("body");return result;});}
      catch(e){assert.ok(["fixture flush","fixture lookup","fixture deadline"].includes(e.message));}
      return {kind:"post-result",exec,result};
    },
    complete:async(_exec,slot)=>slot.result
  },()=>1);
  const checkpointPass=nested || flush&&!abort;
  const timeoutPass=fault!=="lookup" && (!budget||fault!=="deadline");
  const time="(timeoutNext "+(fault!=="lookup")+" "+budget+" "+(fault!=="deadline")+")";
  const cp="(Checkpoint.toolNext true "+nested+" "+abort+" ."+(flush?"ok":"failed")+")";
  const d="(bundled "+literal(kind)+" "+timeoutFirst+" "+time+" "+cp+" false true)";
  check.observe("nativeCount "+d,calls.filter(x=>x==="body").length);
  assert.equal(lookups.length,kind==="dispatch"&&(timeoutFirst||checkpointPass)?1:0);
  assert.equal(calls.filter(x=>x==="flush").length,kind==="dispatch"&&!nested&&(!timeoutFirst||timeoutPass)?1:0);
  cases++;
}

(async()=>{
  const hooks=[
    {name:"a",global:false,accepts:true},
    {name:"a",global:false,accepts:false},
    {name:"last",global:true,accepts:false}];
  const scripts=[[],[[0]],[[0,0]],[[1,0,0],[1,1],[2,2]],[[4],[0],[2],[1],[0,2,3],[1]],
    [[0,1,2],[2,1,0]],[[0],[1],[2],[3]]];
  for(let n=0;n<=hooks.length;n++)for(const scoped of [true,false])for(const script of scripts)
    await compareChain(hooks.slice(0,n),scoped,script);
  for(const throws of [false,true])compareNested(throws);
  for(const budget of [false,true])for(const flush of [false,true])for(const abort of [false,true])
    for(const nested of [false,true])for(const kind of ["dispatch","post-result","final-result"])
      for(const timeoutFirst of [true,false])for(const fault of ["none","lookup","deadline"])
      await compareBundled({budget,flush,abort,nested,kind,timeoutFirst,fault});
  console.log("Recorded "+check.write()+" Cordis continuation and batch entry observations in "+cases+" scenarios.");
})().catch(e=>{console.error(e);process.exitCode=1;});
