// Native AbortController / AbortSignal.any supply timestamps and identity.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {oracle,literal:L}=require("./oracle.cjs");
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const tree=file("api/gateway/src/index.ts");
const names=["NEVER_ABORTED_SIGNAL","methodSignal","cancellableStream","streamAbortFailure","remoteCancelled"];
const src=load(declarations(tree,names),"({methodSignal,cancellableStream,NEVER_ABORTED_SIGNAL})",
  {remoteErrorOf:()=>undefined,RemoteError:Error});
const defs=["open GatewayCancel",
  'private def pending (pairs : List (Nat × String)) (k : Nat) := (pairs.find? (fun p => p.1 == k)).map Prod.snd',
  'private def readReason (c : Config) (pre : List (Nat × String)) (after : List (Notice String)) := (reason (select c) (initial (select c) (pending pre)) after).toList.toArray',
  'private def effectName : Effect String → String | .pull => "pull" | .item a => "item:" ++ a | .unlink => "unlink" | .closeUplink => "close" | .returnIterator => "return"',
  'private def observeRun (c : Config) (clean : Cleanup) (ds : List (Demand String String)) := ((run (select c) clean none ds).map effectName).toArray'
];
const check=oracle(out,"GatewayCancelObservations","GatewayCancel",defs);
const list=xs=>"["+xs.join(",")+"]";
const config=(carrier,peer,uplink,stream)=>"⟨"+[carrier==null?"none":"some "+carrier,1,peer,uplink,stream].join(",")+"⟩";
function sources(carrier,peer,uplink,stream) {
  const cs=Array.from({length:5},()=>new AbortController());
  const request={peer:{signal:cs[peer].signal},...(carrier==null?{}:{signal:cs[carrier].signal}),...(uplink?{uplink:{}}:{})};
  return {cs,build:()=>src.methodSignal(request,cs[1],stream),term:config(carrier,peer,uplink,stream)};
}
function reasonCases() {
  for(const carrier of [null,0,1,2])for(const peer of [1,2])for(const uplink of [false,true])for(const stream of [false,true]){
    for(const [before,after] of [[[],[4,2,1,0,1]],[[2,0,1],[0,1]],[[1,2],[4,0]],[[4],[0,1,2]]]) {
      const {term,cs,build}=sources(carrier,peer,uplink,stream),pre=[],ns=[];
      for(const k of before){cs[k].abort("pre"+k);pre.push("("+k+","+L("pre"+k)+")");}
      const signal=build(),actual=cs.findIndex(c=>c.signal===signal);
      const identity=actual>=0?actual:signal===src.NEVER_ABORTED_SIGNAL?7:8;
      check.observe("(select ("+term+" : Config)).token 7 8",identity);
      const verify=()=>check.observe("readReason "+term+" "+list(pre)+" "+list(ns),signal.aborted?[signal.reason]:[]);
      verify();
      for(const [i,k] of after.entries()){const r="post"+i;cs[k].abort(r);ns.push("⟨"+k+","+L(r)+"⟩");verify();}
    }
  }
}
const tick=()=>new Promise(resolve=>setImmediate(resolve));
// Every name selects a controlled scheduling operation, independently of what
// the generator actually emits. Nonparticipants can signal in either window.
async function trace(steps,{hasReturn=true,closeOK=true,sync=false}={}) {
  const {term,cs,build}=sources(0,2,false,true), signal=build(),observed=[],demands=[];
  const unlink=signal.removeEventListener.bind(signal);
  signal.removeEventListener=(...args)=>{if(args[0]==="abort")observed.push("unlink");return unlink(...args);};
  let resolveNext, rejectNext, command, value;
  const iterator={next(){
    observed.push("pull");
    if(command==="throw")throw Error("fixture next threw");
    if(command==="both-ready"){cs[2].abort("during");return {value,done:false};}
    return new Promise((resolve,reject)=>{resolveNext=resolve;rejectNext=reject;});
  }};
  if(hasReturn)iterator.return=async()=>{observed.push("return");return {done:true};};
  const source={[sync?Symbol.iterator:Symbol.asyncIterator]:()=>iterator};
  const wrapped=src.cancellableStream(source,"fixture/read",{signal,close:async()=>{
    observed.push("close");if(!closeOK)throw Error("fixture close failed");
  }});
  for(const [i,name] of steps.entries()){
    if(name==="stop"){
      demands.push(".stop");
      await wrapped.return().catch(()=>{});
    }else{
      const before=[],during=[];
      command=name;value="v"+i;
      const fire=(k,when,where)=>{cs[k].abort(when);where.push("⟨"+k+","+L(when)+"⟩");};
      if(name==="before" || name==="other-before")fire(name==="before"?2:4,"before",before);
      let winner=".next false "+L(value);
      resolveNext=undefined;rejectNext=undefined;
      const reply=wrapped.next().then(r=>{if(!r.done)observed.push("item:"+r.value);},()=>{});
      await tick();
      if(name==="both-ready")during.push('⟨2,"during"⟩');
      else if(name==="abort-first" || name==="value-first"){
        if(name==="value-first")resolveNext?.({value,done:false});
        fire(2,"during",during);
        if(name==="abort-first"){resolveNext?.({value,done:false});winner=".abort";}
      }else if(name==="other-during"){fire(4,"irrelevant",during);resolveNext?.({value,done:false});}
      else if(name==="failure" || name==="throw"){winner=".failed";rejectNext?.(Error("fixture failure"));}
      else if(name==="finish"){winner='.next true ""';resolveNext?.({done:true});}
      else resolveNext?.({value,done:false});
      await reply;
      demands.push(".poll ⟨"+list(before)+","+list(during)+","+winner+"⟩");
    }
    check.observe("observeRun "+term+" ⟨"+closeOK+","+hasReturn+"⟩ "+list(demands),observed);
  }
}
(async()=>{
  reasonCases();
  for(const sync of [false,true])for(const hasReturn of [false,true])for(const closeOK of [false,true]){
    for(const steps of [["value","other-during","finish"],["value","stop"],["before"],["value","before"],
      ["other-before","abort-first","value"],["value-first","value"],["both-ready","value"],
      ["value","failure"],["throw"]])await trace(steps,{sync,hasReturn,closeOK});
  }
  console.log("Recorded "+check.write()+" native signal and stream cutoff observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
