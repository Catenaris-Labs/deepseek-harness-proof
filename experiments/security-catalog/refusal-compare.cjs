// Results come from the actual policy, gateway denial throw, RPC error
// encoder and HTTP Response.json. Only registration, callbacks and I/O are fixtures.
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,root);
const runtime = require("./gateway-runtime-fixture.cjs")(compiler,root);
const {Policy} = require("./gateway-fixture.cjs")(compiler,root);
const {oracle} = require("./oracle.cjs");
require("./extract-refusal.cjs")(compiler,root,out);
const tree=file("api/gateway/src/index.ts"), access=file("api/gateway/src/access.ts");
const callResources=load(declarations(access,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources");
const constants=["NEVER_ABORTED_SIGNAL","EMPTY_ASYNC_ITERABLE","SRC_JSON_CODEC"];
const Gateway=methods(tree,["invokeRpc","invokePrepared","prepareInvocation"],{...runtime.gatewayFns,...runtime,callResources,
  ...load(declarations(tree,constants),"({"+constants.join(",")+"})")});
const fullResponse=load(declarations(file("client/connection/src/rpc-host.ts"),["fullResponse"]),"fullResponse");
const checks=oracle(out,"RefusalObservations","Refusal",["open Refusal", 'private def sess (s : String) := Remote.session s']);
const q=JSON.stringify, list=xs=>"["+xs.join(",")+"]";
const warningChecks=require("./policy-warning-compare.cjs")(compiler,root,out);
const cases=[
  ["S","allow"],["S","deny","first"],["S","deny","second"],["S","throw"],
  ["T","deny","other resource"],["T","unconditional"],["S","deny",""],["S","deny",'public "note"'],
  ["S","deny","unused action",true],["S","later"],["global","unconditional"]
];
async function run({owner=false,ep="fixture/read",ids=["S"],state="installed",rules=[],ex="absent",fault="private A"}={}) {
  const [namespace,method]=ep.split("/");
  let bindingReads=0,lookups=0,entries=0,iteration=0;
  const pol=new Policy();
  const thrown=new Error(fault);
  const compareWarnings=warningChecks.attach(pol,thrown);
  pol.policies=new Map();
  const ruleTerms=rules.map(i=>{
    const [id,what,reason,other]=cases[i];
    const a=other?"other/method":ep;
    const answer=what==="throw"?"(.failed "+q(fault)+")":what==="deny"?"(.deny "+q(reason)+")":".allow";
    const cb=what==="unconditional"?"none":what==="later"?'(some (fun n _ => if n == 0 then .allow else .deny "later"))':
      "(some (fun _ _ => "+answer+"))";
    return "⟨"+(id==="global"?"Remote.global":"sess "+q(id))+",#["+q(a)+"],"+cb+"⟩";
  });
  if(state!=="absent") pol.policies.set("member",{kind:"member",policy:{
    bindings(){bindingReads++;
      if(state==="failed")throw thrown;
      return rules.map(i=>{
        const [id,mode,reason,other]=cases[i];
        return {resource:id==="global"?{kind:"global"}:{kind:"session",id},role:{actions:[other?"other/method":ep]},
          condition:mode==="unconditional"?undefined:()=>{if(mode==="throw")throw thrown;
            if(mode==="later")return iteration++===0?{kind:"allow"}:{kind:"deny",reason:"later"};
            return mode==="allow"?{kind:"allow"}:{kind:"deny",reason};}};
      });},
    explain:ex==="absent"?undefined:()=>{if(ex==="failed")throw thrown;return ex;}
  }});
  const d={service:namespace,namespace,method,parameters:[],invocation:{kind:"direct"},result:{mode:"src-json"}};
  const target={[method]:()=>{entries++;}};
  target.typertRemote={service:target,serviceKey:namespace,namespace};
  const ctx={get:()=>target,extend:()=>ctx};
  const g=new Gateway();
  g.ctx={remoteAccess:pol,typert:{resources:{entries:()=>[]}}};
  g.resolveDescriptor=()=>d;
  g.resourceReaders=()=>ids==="global"?undefined:{session:()=>ids===null?[]:ids};
  g.resolveReceiverContext=async()=>{lookups++;return ctx;};
  const id="request-1", signal=new AbortController().signal;
  const result=await g.invokeRpc(ep,{args:{}},signal,{principal:{kind:owner?"owner":"member"},signal});
  const res=fullResponse(id,result);
  assert.match(res.headers.get("content-type"),/^application\/json/);
  const body=await res.text();
  const groups=ids==="global"?"[]":ids===null?'[("session",none)]':list(['("session",some '+list(ids.map(s=>"some "+q(s)))+')']);
  const exp=ex==="failed"?"(.failed "+q(fault)+")":ex==="absent"?".absent":'(.reason '+q(ex)+')';
  const p=state==="installed"?'(.installed '+list(ruleTerms)+' '+exp+')':state==="failed"?"(.failed "+q(fault)+")":".absent";
  const args=[owner,q(ep),groups,p].join(" ");
  assert.equal(lookups,Number(result.ok));
  assert.equal(entries,Number(result.ok));
  assert.ok(bindingReads<=1);
  if(!result.ok)assert.equal(result.error.code,"remote-access/denied");
  checks.observe("(decision "+args+").toList.toArray", result.ok?[]:[result.error.details.reason]);
  checks.observe("((rejected "+q(id)+" "+args+").map AccountWire.Output.text).toList.toArray",result.ok?[]:[body]);
  compareWarnings(owner,args);
  return body;
}
(async()=>{
  for(const ids of [["S"],["S","T"],["T","S"],["S","S"],null,"global"]) {
    for(const rules of [[],[0],[1,2],[2,1],[1,0],[1,3,0],[0,3],[4,5],[4,1,0],[6,2],[7],[8],[9],[10]])
      await run({ids,rules,ex:"fallback"});
  }
  for(const state of ["absent","failed","installed"])for(const ex of ["absent","failed","","explicit reason"])
    for(const owner of [false,true])await run({state,ex,owner});
  for(const ids of [null,["S"]])for(const owner of [false,true])await run({ep:"remoteAccess/follow",ids,owner,state:"failed"});
  for(const variant of [{state:"failed"},{rules:[1,3]},{ex:"failed"}])
    assert.equal(await run({...variant,fault:"private A"}),await run({...variant,fault:"private B"}));
  assert.equal(await run({state:"failed"}),await run({ex:"policy-failed"}));
  for (const ep of ["fixture/read","remoteAccess/follow"]) {
    const absent={ep,state:"absent"};
    const valid=await run({...absent,ids:["S"]});
    assert.equal(valid,await run({...absent,ids:["T","S","T"]}));
    assert.equal(valid,await run({...absent,ids:"global"}));
    assert.notEqual(valid,await run({...absent,ids:null}));
  }
  console.log("Policy warning and suppression observations:",warningChecks.write());
  console.log("Policy decision and serialized HTTP refusal observations:",checks.write());
})().catch(e=>{console.error(e);process.exitCode=1;});
