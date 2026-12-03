// Hold actual dispatch promises at the host boundary. Only the chosen promise
// settles per turn, so lastFirst and firstFirst prescribe genuine race winners.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const [compiler,dsh,out]=process.argv.slice(2);
const {execute}=require("./waterfall-fixture.cjs")(compiler,dsh);
const {literal}=require("./oracle.cjs");
const lines=["import BatchAdmissionFixtures","open HarnessSecurity.BatchAdmissionFixtures"];
const list=xs=>"["+xs.map(literal).join(",")+"]";
const opt=x=>x===undefined?"none":"(some "+x+")";
const immediate=()=>new Promise(r=>setImmediate(r));
let count=0;

async function compare(options) {
  const modes=options.modes??Array(5).fill("parallel");
  const kinds=options.kinds??modes.map(()=>"dispatch");
  const {lastFirst=false,limit=2,alreadyAborted=false,wobble,abortPrepare,abortWinner,fault="",target=0}=options;
  const controller=new AbortController(),events=[],reads=[],pending=new Map(),starts=new Map();
  let status,seq=0;
  if(alreadyAborted)controller.abort();
  const at=(stage,i)=>fault===stage&&target===i;
  function fail(stage,i){if(at(stage,i))throw Error("fixture "+stage);}
  const agent={session:{append(tag,row,refs){
    if(tag==="tool/call") {
      const i=JSON.parse(row.arguments).i;
      fail("start",i);
      fail("skip",i);
      starts.set(seq,i);
    } else {
      assert.equal(tag,"tool/result");
      const i=starts.get(refs.sourceEventSeqs[0]);
      if(row.error?.code==="ABORTED_BEFORE_DISPATCH")events.push("skip:"+i);
    }
    return {seq:seq++};
  }}};
  const pipe={
    executionMode(exec) {
      const i=exec.arguments.i,first=!reads.includes(i);
      reads.push(i);fail("classify",i);
      return {kind:first&&i===wobble?"exclusive":modes[i]};
    },
    async prepare(exec) {
      const i=exec.arguments.i;
      events.push("prepare:"+i);
      if(i===abortPrepare)controller.abort();
      fail("prepare",i);
      if(at("duringPrepare",i)) {
        const first=[...pending.keys()][0];assert.notEqual(first,undefined);
        pending.get(first).reject(Error("fixture earlier dispatch"));pending.delete(first);
        // The source then-handler sets schedulerFailure before this prepare returns.
        await Promise.resolve();await Promise.resolve();
      }
      return {kind:kinds[i],exec,result:{content:[]}};
    },
    dispatch(exec) {
      const i=exec.arguments.i;
      events.push("dispatch:"+i);assert.ok(!pending.has(i));
      return new Promise((resolve,reject)=>pending.set(i,{resolve,reject}));
    },
    async complete(exec,slot) {fail("commit",exec.arguments.i);return slot.result;}
  };
  const calls=modes.map((_,i)=>({id:"shared-id",name:"same-tool",arguments:JSON.stringify({i})}));
  const operation=execute({calls,agent,log:{turn:1,step:1},signal:controller.signal,maxParallelToolCalls:limit},pipe,()=>2)
    .then(()=>{status="done";},e=>{assert.match(String(e),/fixture/);status="failed";});
  for(let t=0;status===undefined;t++){
    assert.ok(t<30+modes.length,"fixture made no progress");
    await immediate();
    if(status!==undefined)break;
    assert.ok(pending.size>0,"source did not reach a dispatch wait");
    const i=lastFirst?[...pending.keys()].at(-1):[...pending.keys()][0];
    const p=pending.get(i);pending.delete(i);
    if(i===abortWinner)controller.abort();
    if(at("reject",i))p.reject(Error("fixture reject"));
    else p.resolve({kind:"post-result",result:{content:[]}});
  }
  await operation;
  const scenario="⟨"+[list(modes),list(kinds),limit,lastFirst,alreadyAborted,opt(wobble),opt(abortPrepare),
    opt(abortWinner),literal(fault),target].join(",")+"⟩";
  const prepared=events.filter(e=>e.startsWith("prepare:")).length;
  lines.push("#guard observe "+scenario+" == "+literal([status,String(prepared),...reads.map(i=>"mode:"+i),...events]));
  count++;
}

async function comparePlanning(agentPresent,toolsPresent) {
  const sourceArgs=[["","{}"],["null","null"],["3","3"],['"abc"','"abc"'],["{broken",undefined],
    ['{"same":1,"same":2}','{"same":2}'],[" { } ","{}"],["[]","[]"],["false","false"]];
  const agent={},tools={},signal=new AbortController().signal,seen=[];
  const calls=sourceArgs.map(([raw],i)=>({id:"shared",name:i%2?"read":"view",arguments:raw}));
  await execute({calls,signal,...agentPresent?{agent}:{},...toolsPresent?{toolSet:tools}:{}},{
    executionMode:()=>({kind:"parallel"}),
    prepare:async exec=>{
      assert.equal(exec.signal,signal);
      assert.equal(Object.hasOwn(exec,"agent"),agentPresent);
      assert.equal(Object.hasOwn(exec,"toolSet"),toolsPresent);
      if(agentPresent)assert.equal(exec.agent,agent);
      if(toolsPresent)assert.equal(exec.toolSet,tools);
      seen.push([exec.callId,exec.name,JSON.stringify(exec.arguments),exec.agent===agent?"1":"-",
        exec.toolSet===tools?"2":"-","3"]);
      return {kind:"final-result",exec,result:{content:[]}};
    },
    dispatch:()=>assert.fail("unexpected dispatch"),complete:async(_e,slot)=>slot.result
  },()=>2);
  const blocks="(["+calls.map(b=>"⟨"+[b.id,b.name,b.arguments].map(literal).join(",")+"⟩").join(",")+"] : List HarnessSecurity.BatchAdmission.Block)";
  const cases=(f,otherwise)=>sourceArgs.reduceRight((rest,[raw,v])=>
    "if x = "+literal(raw)+" then "+f(raw,v)+" else "+rest,otherwise);
  const parse="(fun x => "+cases((_raw,v)=>v===undefined?"none":"some "+literal(v),"none")+")";
  const text="(fun x => "+cases(raw=>literal(JSON.stringify(raw)),literal("unused"))+")";
  const plan="HarnessSecurity.BatchAdmission.inputOf "+parse+' "{}" '+text+
    (agentPresent?" (some 1)":" none")+(toolsPresent?" (some 2)":" none")+" 3";
  const repr='(fun v => [v.callId,v.name,v.args,(v.agent.map toString).getD "-",(v.toolSet.map toString).getD "-",toString v.signal])';
  lines.push("#guard (("+blocks+".map ("+plan+")).map "+repr+").toArray.map List.toArray == "+literal(seen));
}

async function compareLimit(value) {
  let actual;
  try {
    await execute({calls:[],signal:new AbortController().signal,maxParallelToolCalls:value},{},()=>2);
    actual="accepted";
  } catch(e) {
    assert.ok(e instanceof RangeError);
    actual=e.message;
  }
  const args=[value!==undefined,Number.isInteger(value),value<1].join(" ");
  lines.push('#guard (match HarnessSecurity.BatchAdmission.entry '+args+
    ' with | .error message => message | .ok _ => "accepted") == '+literal(actual));
}

(async()=>{
  await compare({modes:[]});
  for(const n of [1,3,5])for(const limit of [1,2,4])for(const lastFirst of [false,true])
    for(const kinds of [Array(n).fill("dispatch"),Array.from({length:n},(_,i)=>["post-result","dispatch","final-result"][i%3])])
      for(const modes of [Array(n).fill("parallel"),Array.from({length:n},(_,i)=>i%2?"exclusive":"parallel")])
        await compare({modes,kinds,limit,lastFirst});
  for(const lastFirst of [false,true])for(const limit of [1,3]) {
    for(const wobble of [0,1,3])await compare({lastFirst,limit,wobble});
    for(const abortPrepare of [0,2,4])await compare({lastFirst,limit,abortPrepare});
    for(const abortWinner of [0,2,4])await compare({lastFirst,limit,abortWinner});
    for(const fault of ["start","classify","reject","prepare"])for(const target of [0,2,4])
      await compare({lastFirst,limit,fault,target});
    for(const modes of [Array(5).fill("parallel"),Array(5).fill("exclusive")]) {
      await compare({alreadyAborted:true,modes,limit,lastFirst});
      await compare({alreadyAborted:true,modes,limit,lastFirst,fault:"skip",target:2});
    }
  }
  for(const kinds of [Array(5).fill("dispatch"),Array(5).fill("final-result")])
    await compare({limit:1,kinds,fault:"commit",target:2});
  await compare({limit:3,fault:"duringPrepare",target:1});
  for(const a of [true,false])for(const t of [true,false])await comparePlanning(a,t);
  for(const v of [undefined,1,2,0,-1,1.5,NaN,Infinity,-Infinity])await compareLimit(v);
  fs.writeFileSync(path.join(out,"BatchAdmissionObservations.lean"),lines.join("\n")+"\n");
  console.log("Recorded "+count+" complete batch mode-read, prepare, dispatch, skip and termination traces plus 4 complete argument-planning and 9 limit observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
