// Pull the original async iterator. Its filesystem, watcher and cancellation
// are in memory; notifications received during watch initialization stay queued.
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {oracle}=require("./oracle.cjs");
class RemoteError extends Error {constructor(code,msg){super(msg);this.code=code}}
const Feed=require("./workspace-feed-fixture.cjs")(compiler,root,RemoteError);
const check=oracle(out,"FileWatchObservations","FileWatch",["open FileWatch"]);
const key="/work/selected",rootKey="/work";
const t=k=>({targetKey:k,displayPath:k+"-display"});
const fixtures={
  missing:{},file:{kind:"file",version:"fresh-1"},next:{kind:"file",version:"fresh-2"},
  directory:{kind:"directory",version:"dir"},outside:{kind:"directory",version:"dir",outside:true},
  error:{error:true},cancel:{kind:"file",version:"never",cancel:true}
};
const str=JSON.stringify;
function sampleTerm(s){
  const read=s.error?"none":s.kind?'some (some ⟨'+str(s.kind)+','+str(s.version)+'⟩)':'some none';
  return '⟨'+read+','+!s.outside+','+!!s.cancel+'⟩';
}
async function trial(wakes,order,prequeued,tag){
  const abort=new AbortController(), effects=[],listeners=new Map(),seen=[];
  const target=t(key),scope=t(rootKey);
  const seq=order.map(x=>fixtures[x]);
  let queuedNative,setup=true,closed=0,at=0,current,releaseRoot;
  const barrier=new Promise(ok=>{releaseRoot=ok});
  const ctx={on:(k,fn)=>listeners.set(k,fn),effect:fn=>effects.push(fn),logger:{error:e=>{throw e}},fs:{
    resolve:async(p,opts)=>{
      if(p===rootKey){await barrier;return scope}
      assert.equal(opts.cwd,rootKey);assert.equal(p,"selected");return target;
    },stat:async x=>{
      assert.equal(x,target);
      if(setup){setup=false;return {type:"file",version:"initial"}}
      current=seq[at++];
      if(current===undefined||current.error)throw new RemoteError("fixture/stop","end of observation");
      if(current.cancel)abort.abort();
      return current.kind?{type:current.kind,version:current.version}:undefined;
    },contains:(r,t)=>{assert.equal(r,scope);assert.equal(t,target);return !current.outside;},
    processPath:x=>{assert.equal(x,target);return x.targetKey;},
    watch:async(x,cb)=>{assert.equal(x,target);queuedNative=cb;return async()=>{closed++}}
  }};
  const service=new Feed(ctx);
  function emit(k){
    if(k==="native"){queuedNative();return}
    listeners.get("fs/observed")(t(k==="hit"?key:"/work/other"),{kind:"present",version:tag});
  }
  const stream=service.follow(rootKey,"selected",abort.signal);
  const first=stream.next();
  const split=prequeued?wakes.findIndex(k=>k==="native"):-1;
  const n=prequeued?(split<0?wakes.length:split):0;
  wakes.slice(0,n).forEach(emit);releaseRoot();
  assert.deepEqual((await first).value,{kind:"ready"});
  wakes.slice(n).forEach(emit);
  // Add a terminal read outside the finite prefix. Its injected failure closes
  // the actual iterator and cannot add a frame.
  queuedNative();
  try{
    for await(const frame of stream){assert.equal(frame.kind,"change");seen.push(frame.change)}
  }catch(e){if(!(e instanceof RemoteError))throw e;assert.ok(["workspace-file/outside-workspace","fixture/stop"].includes(e.code))}
  assert.equal(closed,1);await effects[0]();
  const names=wakes.map(k=>k==="native"?'⟨'+str(key)+',"watch",none⟩':
    '⟨'+str(k==="hit"?key:"/work/other")+',"display",some '+str(tag)+'⟩');
  const frames=seen.map(row=>{
    assert.equal(row.absolutePath,key);
    if(row.absent)assert.deepEqual(row,{absolutePath:key,absent:true});
    return '⟨'+str(row.absolutePath)+','+(row.absent?'none':'some '+str(row.version))+'⟩';
  });
  const term='drain '+str(key)+' ['+names.join(',')+'] ['+seq.map(sampleTerm).join(',')+']';
  check.observe('('+term+' == (['+frames.join(',')+'] : List Change))',true);
}
(async()=>{
  const seqs=[[],["other"],["hit"],["other","hit","other"],["hit","other","native","hit"],
    ["native","hit","other","native","native"]];
  for(const wakes of seqs)for(const first of Object.keys(fixtures))for(const queued of [false,true])for(const tag of ["one","two"]){
    const n=wakes.filter(k=>k!=="other").length;
    const order=Array.from({length:n},(_,i)=>i===0?first:i%2?"next":"missing");
    await trial(wakes,order,queued,tag);
  }
  console.log("Original workspace file watch traces:",check.write());
})().catch(e=>{console.error(e);process.exitCode=1});
