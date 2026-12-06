// Use the stock registration/consumption/disposal methods. Each gateway has
// its own generation and an in-memory owner connection on a shared Host bus.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal} = require("./oracle.cjs");
const {stockBus:bus,filter} = require("./approval-registry-fixture.cjs")(compiler,dsh);
const feed = require("./event-source-fixture.cjs")(compiler,dsh);
const gateway = require("./approval-gateway-fixture.cjs")(compiler,dsh);
const observe = require("./approval-observer.cjs")(compiler,dsh);
const {Slot} = require("./native-approval-fixture.cjs")(compiler,dsh);
const api = file("api/remotes/src/index.ts"), host=file("api/gateway/src/index.ts");
const table = load(declarations(file("api/remotes/src/remote-events.ts"),["API_REMOTE_FORWARDED_EVENTS"]),"API_REMOTE_FORWARDED_EVENTS");
const queue = only(api,n=>ts.isClassDeclaration(n)&&n.name?.text==="RemoteEventQueue");
const Queue = load(declarations(api,["remoteEventSourceEndReason"])+"\n"+queue.getText(),"RemoteEventQueue",{Deque:feed.Deque});
const create = load(declarations(api,["remoteEventSource","forwardWaterfall"]),"remoteEventSource",
  {API_REMOTE_FORWARDED_EVENTS:table,RemoteEventQueue:Queue,carrierKeyOf:x=>x});
const lifetime = methods(host,["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"],{});
const remote = file("api/gateway/src/client/remote-events.ts");
const clientClass = only(remote,n=>ts.isClassDeclaration(n)&&n.name?.text==="ClientRemoteEvents");
const jsonValue = file("typert/protocol/src/json-value.ts");
const isRemoteJsonValue = load(declarations(jsonValue,["isRemoteJsonValue","visitJsonValue"]),"isRemoteJsonValue");
const Client = load(declarations(remote,["privateEvents","REMOTE_EVENT_NEXT"])+clientClass.getText(),"ClientRemoteEvents",
  {randomUUID:()=>"probe",isRemoteJsonValue});
const ClientService = methods(file("api/gateway/src/client/index.ts"),["$on"],{});
const ask = "approval/request";
const check = oracle(out,"ApprovalSourceObservations","ApprovalSources",[
  "open HarnessSecurity.ApprovalSources HarnessSecurity.WebApproval",
  "private def observedRegistry (ops : List Action) := registrationHistory ApprovalSources.empty (ops.flatMap fun op => (changes op).map fun change => (change, match op with | .mount ctx _ => ctx % 2 == 0 | _ => true))",
  "private def ids (x : List Nat) := (x.map toString).toArray",
  'private def attempt (id : Nat) (value : Replies.Answer) : Attempt := ⟨⟨some 0, some 0, true⟩,"evt" ++ toString id,⟨[(0,⟨"client",id,true⟩)],1,some [0]⟩,⟨"client","evt" ++ toString id,id,"owner","answer",false,value⟩,.waiting⟩',
  'private def audits (rows : List Lean.Json) := rows.map (fun r => #[Fork.kind r,Fork.txt (Fork.data r) "id", if Fork.kind r == "approval/asked" then Fork.txt (Fork.data r) "toolName" else Fork.txt (Fork.data r) "outcome"]) |>.toArray',
]);
const list = terms => "["+terms.join(",")+"]";
function clientService(events) {
  const instance = new Client({}, {registerGenerationSource:()=>()=>{}}, undefined);
  return Object.assign(new ClientService(),{events:instance,ctx:{events}});
}
async function privateRouting() {
  const events=bus(), service=clientService(events), target={events};
  for(const key of ["",ask,"approval/request/α","internal/dispatch","🧪"]){
    const frame={event:key,request:{toolName:"probe"}};
    const signal=new AbortController().signal;
    let publicCalls=0;
    const removePublic=events.on(key,()=>{publicCalls++;});
    const remove=service.$on(key,req=>{assert.equal(req.agent,target);return "allowed-once";});
    check.observe("subscriptionPrivateKey "+literal("probe")+" "+literal(key),service.events.eventKey(key));
    const value=await service.events.dispatchWaterfall(target,frame,signal);
    assert.deepEqual(value,{kind:"result",value:"allowed-once"});
    remove();
    assert.deepEqual(await service.events.dispatchWaterfall(target,frame,signal),{kind:"next"});
    assert.equal(publicCalls,0);
    removePublic();
  }
}
function prefixes() {
  for(const limit of [0,1,2,3,table.length-1,table.length]) {
    const events=bus(), clean=[], names=[];
    const stop = Error("end of observed prefix");
    try {
      create({on(name,fn){
        if(names.length===limit) throw stop;
        names.push(name); const remove=events.on(name,fn); clean.push(remove); return remove;
      }})(new AbortController().signal);
    } catch(e) { assert.equal(e,stop); }
    const records=events._hooks[ask] ?? [];
    check.observe("(registry ApprovalSources.empty [.mount 0 "+limit+"]).fresh",records.length);
    check.observe("(hostNames.take "+limit+").toArray",names);
    for(const dispose of clean) dispose();
  }
}
async function scenario({values,dispose=[],accepted=null,guard=false,late=false,replace=false}) {
  const events=bus(), bindings=new Map(), ops=[], terms=[], removals=[], seen=[], ticks=[], rows=[];
  const controller=new AbortController(), replies=[];
  let previousGateway, activeKey;
  const agent={id:"session",ctx:{effect:fn=>fn()},session:{append(tag,data){
    rows.push([tag,data.id,data.toolName??data.outcome]);
    if(late && tag==="approval/decided") controller.abort();
  }}};
  if(accepted!==null) agent[filter]=ctx=>ctx.registration===accepted;
  const removePrivate=clientService(events).$on(ask,()=>{throw Error("private callback reached through Host approval");});
  ops.push('.client "probe" "approval/request" 0');
  for(let id=0;id<values.length;id++){
    const context={...events.ctx, registration:id, [filter]:()=>id % 2 === 0};
    if(replace && id>0) { await removals[id-1](); ops.push(".dispose "+(id-1)); }
    const key="evt"+id, value=values[id], peer=feed.peer("owner");
    activeKey=key;
    const Gateway=gateway(replace ? ()=>activeKey : ()=>key);
    const gw=replace && previousGateway ? previousGateway : new Gateway();
    previousGateway=gw;
    for(const name of ["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"]) gw[name]=lifetime.prototype[name];
    const owner={id:"client",peer,answers:true,deliveries:new Map(),queue:{end(){},push(frame){
      if(frame.type!=="waterfall") return;
      assert.equal(frame.eventId,key); seen.push(id);
      const outcome=value==="next"?{kind:"next"}:{kind:"result",value};
      const pending=gw.dispatchRpc("answer",{args:{clientId:"client",eventId:key,outcome}},peer.signal,peer);
      replies.push(pending.then(r=>assert.ok(r.ok)));
    }}};
    gw.pendingRemoteEvents=new Map(); gw.remoteEventClients=new Map([["client",owner]]);
    const source=create({on(name,fn){
      events.ctx=context;
      const off=events.on(name,fn);
      if(name===ask) bindings.set(events._hooks[ask].at(-1).callback,id);
      return off;
    }});
    removals.push(gw.registerRemoteEvents(source,{home:"local"}));
    ops.push(".mount "+id+" "+table.length);
    terms.push(value==="next"?".next":"(.result "+literal(value)+")");
  }
  for(const id of dispose){ await removals[id](); ops.push(".dispose "+id); }
  const [,callbacks]=events._resolve("waterfall",[agent,ask]);
  const has=accepted!==null, allow=has?"(fun c => c == "+accepted+")":"(fun _ => true)";
  const actionList=list(ops), state="(observedRegistry "+actionList+")";
  const selected="(ApprovalProfile.snapshot "+state+" "+has+" "+allow+")";
  check.observe("ids "+selected,callbacks.map(fn=>String(bindings.get(fn))));
  const Service=observe((marker,_input,v)=>{ticks.push(marker==="failed"||marker==="answer"?"normalize":marker);return v;},"audit",()=>agent);
  const svc=Object.assign(new Service(),{effectivePolicy:()=>"ask",approvalStateOf:()=>({turnOpen:true}),ctx:events});
  const slot=new Slot(), exec={name:"probe",arguments:{},agent,signal:controller.signal,callId:"call"};
  const reads=[];
  slot.ctx={get:()=>svc,waterfall:async()=>({kind:"ask"})};
  slot.createExecution=()=>({kind:"ready",exec});
  slot.callerCancelled=()=>{reads.push(controller.signal.aborted);return controller.signal.aborted;};
  slot.tools={checkGuards:()=>guard?{reason:"guard"}:undefined};
  slot.materializeFinalResult=x=>x;
  const prepared=await slot.prepare(exec);
  await Promise.all(replies);
  const attempts="(fun id => attempt id (("+list(terms)+" : List Replies.Answer)[id]?.getD .next))";
  const checks='⟨true,true,true,true,true,false,'+guard+','+(reads[1]??false)+','+(reads[2]??false)+',"ask"⟩';
  const run="(ApprovalSources.prepareOn "+state+" "+has+" "+allow+" "+attempts+" "+list(ticks.map(t=>"."+t))+" "+checks+
    ' [] [] ⟨"audit","probe",some "call",none⟩ .null .null)';
  check.observe(run+".2",prepared.kind==="dispatch");
  check.observe("audits "+run+".1",rows);
  check.observe("ids (visited "+attempts+" "+selected+")",seen.map(String));
  for(const remove of removals) await remove();
  removePrivate();
}
function registrationRouting() {
  const events = bus();
  const context = events.ctx;
  // One real interceptor was installed on this service by its constructor.
  assert.equal(events._hooks["internal/listener"].length,1);
  for (const selected of [false,true]) {
    // The filter here is on the context used for registration. Dispatch of
    // the eventual approval has a different receiver and a different filter.
    context[filter] = () => selected;
    for (const name of [...new Set(["internal/update","internal/listener",ask,...table.map(row=>row.event)])]) {
      for (const globalHook of [false,true]) {
        const registrySize = () => events._hooks[name]?.length ?? 0;
        const localSize = () => context.fiber._hooks["internal/update"]?.length ?? 0;
        const old = registrySize(), locals = localSize();
        const off = events.on(name,()=>{}, {global:globalHook});
        const diverted = localSize() === locals+1;
        check.observe("diverts "+selected+" "+literal(name)+" "+globalHook,diverted);
        assert.equal(registrySize(),old+Number(!diverted));
        off();
        assert.equal(registrySize(),old);
        assert.equal(localSize(),locals);
      }
    }
  }
}
async function main(){
  await require("./approval-flight-compare.cjs")({out,table,bus,create,lifetime,gateway,feed,Slot,observe,oracle,literal});
  registrationRouting();
  prefixes();
  await privateRouting();
  const cases=[
    {values:[]},{values:["allowed-once"]},{values:["rejected"]},{values:["next"]},
    {values:["next","allowed-once"]},{values:["next","next","allowed-once"]},
    {values:["rejected","allowed-once"]},{values:["allowed-once","next"]},
    {values:["allowed-once","next"],dispose:[0]},{values:["next","allowed-once"],dispose:[1,1]},
    {values:["allowed-once","rejected"],accepted:1},{values:["allowed-once"],accepted:9},
    {values:["rejected","allowed-once"],replace:true,dispose:[0]},
    {values:["allowed-once","rejected"],replace:true,dispose:[0]},
    {values:["next","allowed-once"],guard:true},{values:["next","allowed-once"],late:true},
  ];
  for(const cfg of cases) await scenario(cfg);
  console.log("Approval sources:",cases.length,"dispatches, 6 mount prefixes,",check.write(),"observations");
}
function stalled(){console.error("Source approval comparison is still pending");process.exitCode=1;}
process.once("beforeExit",stalled);
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>process.off("beforeExit",stalled));
