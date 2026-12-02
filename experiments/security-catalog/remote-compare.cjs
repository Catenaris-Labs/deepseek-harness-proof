// Exercise the pinned gateway, policy engine and session controller in memory.
// Callbacks below supply typed descriptors, arguments and recorded policy inputs.
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {literal, oracle} = require("./oracle.cjs");
const evidence = oracle(out,"RemoteObservations");

const access = file("api/remote-access/src/index.ts");
const principal = file("typert/protocol/src/principal.ts");
const raw = file("api/gateway/src/access.ts");
const callResources = load(declarations(raw,["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]),"callResources");
const Policy = methods(access, ["decide","evaluate","explain","bindingsOf","allows"],{
  ...load(declarations(access,["ALLOW","NO_ALLOW","POLICY_FAILED","FAILED","ALLOWED","FOLLOW_ACTION","sameResource"]),
    "({ALLOW,NO_ALLOW,POLICY_FAILED,FAILED,ALLOWED,FOLLOW_ACTION,sameResource})"),
  principalOf:load(declarations(principal,["principalOf"]),"principalOf")
});
const Controller = methods(file("api/session-controller/src/index.ts"),["list","search"],{Remote:()=>()=>{}});
class FixtureError extends Error {
  constructor(code,message) { super(message); this.code=code; }
}
const Gateway = methods(file("api/gateway/src/index.ts"),["invoke","invokePrepared","prepareInvocation","stream","openStream"],{
  callResources,endpointOf:(ns,m)=>ns+"/"+m,assertPeerLive(){},assertExactArguments(){},validateArguments:(_,args)=>args,
  methodSignal:req=>req.signal,validateBinding(){},isObject:x=>typeof x === "object" && x !== null,
  RemoteError:FixtureError,TypertGatewayError:FixtureError,EMPTY_ASYNC_ITERABLE:[],SRC_JSON_CODEC:{},
  isIterable:x=>Symbol.iterator in x,cancellableStream:s=>s,
  GatewayInvocation:class {constructor(request,service,peer,signal){Object.assign(this,{request,service,peer,signal});} close(){}}
});

const array = xs=>"["+xs.join(",")+"]";
const sessionRows = [{sessionId:"x",snippet:"left"},{sessionId:"y",snippet:"middle"},{sessionId:"x",snippet:"last"}];
const fixtureRules = [
  {kind:"global",actions:["session/list","session/search"],condition:"none"},
  {kind:"session",id:"x",actions:["session/list","session/search"],condition:"none"},
  {kind:"session",id:"y",actions:["session/search"],condition:"deny"},
  {kind:"session",id:"x",actions:["session/list","session/search"],condition:"throw"}
];
function bindings(indices) {
  return indices.map(i=>{
    const r=fixtureRules[i];
    return {role:{actions:r.actions},resource:{kind:r.kind,id:r.id},
      condition:r.condition === "none" ? undefined : ()=>{
        if(r.condition === "throw") throw Error("fixture condition");
        return {kind:r.condition,reason:"fixture"};
      }};
  });
}
function snapshot(indices) {
  if (indices === null) return "none";
  const rules = indices.map(i=>{
    const r=fixtureRules[i];
    return "⟨"+[literal(r.kind),literal(r.id === undefined ? "" : "id:"+r.id),literal(r.actions),
      r.condition !== "none",r.condition === "throw",literal(r.condition)].join(",")+"⟩";
  });
  return "(some "+array(rules)+")";
}
function policy(principal, action, batches) {
  const service=new Policy();
  const [namespace,method]=action.split("/");
  service.ctx={invocation:{peer:{principal},request:{namespace,method}}};
  let reads=0;
  service.report=()=>{};
  service.policies=new Map([["member",{policy:{bindings(){
    const indices=batches[Math.min(reads++,batches.length-1)];
    if(indices === null) throw Error("fixture policy read");
    return bindings(indices);
  }}}]]);
  return service;
}
function groups(kind, ids) {
  if (kind === undefined) return "[]";
  const group = ids === null ? "none" : "some "+array(ids.map(s=>s === null ? "none" : "some "+literal(s)));
  return "[("+literal(kind)+","+group+")]";
}
const sources = [
  {wire:undefined, term:groups()},
  {wire:{session:()=>["x","y"]},term:groups("session",["x","y"])},
  {wire:{session:()=>"x"},term:groups("session",["x"])},
  {wire:{session:()=>undefined},term:groups("session",[])},
  {wire:{session:()=>[]},term:groups("session",null)},
  {wire:{session:()=>["x",""]},term:groups("session",["x",""])},
  {wire:{session:()=>{throw Error("fixture reader");}},term:groups("session",null)}
];
function configure(gateway,namespace,method,mode,receiver,src,service) {
  const descriptor={namespace,method,service:"fixture",parameters:receiver instanceof Controller ? [{wire:"request"}] : [],invocation:{kind:"service"},
    mode:mode === "stream" ? "stream" : undefined};
  const context={get:()=>receiver,extend:scope=>{
    service.ctx=scope;
    receiver.ctx={remoteAccess:service};
    return context;
  }};
  gateway.resolveReceiverContext=async()=>context;
  gateway.resourceReaders=()=>src.wire;
  gateway.resolveDescriptor=(ns,m)=>{
    assert.deepEqual([ns,m],[namespace,method]);
    return descriptor;
  };
  gateway.resolveParameter=async(parameter,validated)=>validated[parameter.wire];
  gateway.ctx={typert:{resources:{entries:()=>[]}},remoteAccess:service};
}
async function gatewayCases() {
  for (const owner of [true,false]) for (const action of ["session/list","remoteAccess/follow"]) {
    const [namespace,method]=action.split("/");
    for (const indices of [null,[],[0],[0,1],[3,1],[1,3]]) for (const src of sources) {
      for (const mode of ["unary","stream"]) {
        const principal={kind:owner ? "owner" : "member"};
        const gateway=new Gateway();
        let entered=false;
        const receiver={[method](){entered=true;return [];}};
        configure(gateway,namespace,method,mode,receiver,src,policy(principal,action,[indices]));
        const req={namespace,method,args:{},peer:{principal},signal:new AbortController().signal};
        try {
          if(mode === "stream") await gateway.stream(req); else await gateway.invoke(req);
          assert.ok(entered);
        } catch(error) {
          assert.equal(error.code,"remote-access/denied",String(error));
          assert.equal(entered,false);
        }
        evidence.observe("gate "+owner+" "+literal(action)+" "+src.term+" "+(indices !== null)+
          " (fun _ _ => "+snapshot(indices)+")",entered);
      }
    }
  }
}
async function itemCases() {
  for(const method of ["list","search"]) for(const identity of ["local","owner","member","unregistered"]) {
    for(const batches of [[[0,1]],[[1,3],[1],[3,1]],[null,[1],[1]],[[],[],[]]]) {
      const action="session/"+method;
      const principal={kind:identity};
      const controller=new Controller();
      const rowTerm=array(sessionRows.map(x=>"⟨"+literal(x.sessionId)+","+literal(x.snippet)+"⟩"));
      for(const hasMore of (method === "search" ? [true,false] : [false])) {
        // Each call starts at the first policy generation.
        const fresh=policy(principal,action,batches);
        if(identity === "local") fresh.ctx.invocation=undefined;
        controller.ctx={remoteAccess:fresh};
        controller.listState={list:async()=>sessionRows,search:async()=>({items:sessionRows,hasMore})};
        const result=await controller[method]({query:"fixture"},new AbortController().signal);
        let state=snapshot(batches.at(-1));
        for(let i=batches.length-2;i>=0;i--) state="if n = "+i+" then "+snapshot(batches[i])+" else "+state;
        if(identity === "unregistered") state="none";
        const term="items "+(identity !== "local")+" "+(!["local","owner"].includes(identity))+
          " (fun n _ => "+state+") "+literal(action)+" 0 "+rowTerm;
        evidence.observe("("+term+" |>.map (fun row => #[row.id,row.payload])).toArray",result.items.map(x=>[x.sessionId,x.snippet]));
        if(method === "search") evidence.observe("searchHasMore "+hasMore,result.hasMore);
      }
    }
  }
}
async function searchCases() {
  const action="session/search";
  const principal={kind:"member"};
  const rowTerm=array(sessionRows.map(r=>"⟨"+literal(r.sessionId)+","+literal(r.snippet)+"⟩"));
  for (const src of [sources[0],sources[2],sources[4]]) {
    for(const read of [[0],[1],[],null]) for(const filter of [[1],[],[3,1]]) for(const more of [false,true]) {
      const controller=new Controller();
      controller.listState={search:async()=>({items:sessionRows,hasMore:more})};
      const gateway=new Gateway();
      configure(gateway,"session","search","unary",controller,src,policy(principal,action,[read,filter]));
      let result;
      try {
        result=await gateway.invoke({namespace:"session",method:"search",args:{request:{query:"fixture"}},
          peer:{principal},signal:new AbortController().signal});
      } catch(error) {
        assert.equal(error.code,"remote-access/denied",String(error));
      }
      const term='searchReply false "session/search" '+src.term+" "+(read !== null)+
        " (fun _ _ => "+snapshot(read)+") (fun _ _ => "+snapshot(filter)+") "+rowTerm+" "+more;
      // Preserve absence versus a successful empty list, order, snippet and hasMore.
      evidence.observe("("+term+" |>.toList.map (fun reply => reply.1.map (fun row => #[row.id,row.payload]) |>.toArray)).toArray",
        result ? [result.items.map(row=>[row.sessionId,row.snippet])] : []);
      evidence.observe("("+term+" |>.toList.map Prod.snd).toArray",result ? [result.hasMore] : []);
    }
  }
}
(async()=>{
  await gatewayCases();
  await itemCases();
  await searchCases();
  console.log("Recorded "+evidence.write()+" gateway and controller observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
