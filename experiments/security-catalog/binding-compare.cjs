// Real pipeline, approval service, gateway registration, wire decoder and reply
// settlement. All three attempts use a harmless in-memory recorder as the tool.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle}=require("./oracle.cjs");
const names=(tree,ids,env={})=>load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
const defs=["open ApprovalBinding", "private def q : Approval.Question := ⟨true,true,\"ask\",false,false,false,\"\"⟩",
  "private def st : Approval.Stages := ⟨true,false,false,false,false,false,true,false,true⟩"];
const checks=oracle(out,"BindingObservations","ApprovalBinding",defs);
const lifetimeDefs=[], traceDefs=[];
const bodyDefs=[];
const bodyChecks=oracle(out,"WaterfallBindingObservations","Waterfall",bodyDefs);
const {bus,execute,installTimeout,installCheckpoint,installFence}=require("./waterfall-fixture.cjs")(compiler,dsh);
const lifetime=oracle(out,"ApprovalLifetimeObservations","ApprovalLifetime",lifetimeDefs);
const val=file("util/values/src/index.ts");
const copy=names(val,["snapshotJsonValue","walkJsonValue","hasIntrinsicConstructor","isIntrinsicObjectPrototype",
  "hasPlainArrayPrototype","hasPlainObjectPrototype","enumerableStringKeys","deepFreeze"]);
const protocol=file("api/gateway/src/stream-protocol.ts"), gwFile=file("api/gateway/src/index.ts");
const lossless=names(file("typert/protocol/src/json-value.ts"),["isRemoteJsonValue","visitJsonValue"]);
const codecs=names(protocol,["projectRemoteEventRequest","isPlainRecord","isRecord","parseRemoteEventResult","exactKeys",
  "isRemoteEventAgentId","isRemoteEventId","isRemoteEventClientId","validId","parseRemoteEventRejection","hasOnlyKeys"],lossless);
const err={TypertGatewayError:Error};
const gwHelpers=names(gwFile,["assertRemoteEventName","assertPeerLive","requireInteractions",
  "parseRemoteEventResultPayload","isObject","isPlainObject"],{...codecs,...err});
const serviceFile=file("interaction/user-approval/src/index.ts"),pipe=file("core/tools/src/pipeline.ts");
const opts=x=>x===undefined?"none":"(some "+literal(x)+")";
const flat=(obj,label)=>Object.entries(obj).flatMap(([k,v])=>[k,label(k,v)]);
const batchCases=require("./batch-approval-compare.cjs")(out);
const yes="allowed-once";
const immediate=()=>new Promise(resolve=>setImmediate(resolve));
let run=0;
async function schedule(answers,{reuse=false,reconnect=false,cancel=false,delay=false,viaBatch=false,multi=false}={}) {
  const scope="sched"+run++,draws=multi?["evt1","evt2","evt3"]:["evt1","evt1","evt2",reuse?"evt1":"evt3"];
  let ticket=0;
  const Gateway=methods(gwFile,["startRemoteEvent","deliverRemoteEvent","dispatchRpc","receiveRemoteEventResult",
    "removeRemoteEventDelivery","removeRemoteEventClient","settleRemoteEvent","cancelRemoteEvent","finishRemoteEvent"],{
    ...gwHelpers,...codecs,...err,randomUUID:()=>{assert.ok(draws.length);return draws.shift();},
    REMOTE_EVENT_RESULT_ENDPOINT:"answer",rpcFailure:e=>({ok:false,error:e}),restoreRemoteEventRejection:()=>Error("fixture")
  });
  const gw=new Gateway(),frames=[],entered=[],tokens=[],asks=[],audits=[],prepared=[];
  const observed=delay?prepared:entered;
  let release;
  const held=new Promise(resolve=>{release=resolve;});
  const peer={principal:{kind:"owner"},interactions:"answer",signal:new AbortController().signal};
  let stream=0;
  let client={answers:true,id:"client",peer,deliveries:new Map(),queue:{end(){},push:f=>{if(f.type==="waterfall")frames.push(f);}}};
  gw.pendingRemoteEvents=new Map();gw.remoteEventClients=new Map([[client.id,client]]);
  const Service=methods(serviceFile,["request","decide"],{...names(serviceFile,["OUTCOMES"]),brandString:x=>x,
    randomUUID:()=>"audit"+(++ticket),scopeTarget:()=>undefined});
  const approval=new Service();
  approval.effectivePolicy=()=>"ask";approval.approvalStateOf=()=>({turnOpen:true});
  const agent={session:{append:(tag,row)=>audits.push([tag,row])}};
  approval.ctx={waterfall:async(_,event,req)=>{
    asks.push(req);
    const o=await new Promise((resolve,reject)=>gw.startRemoteEvent({request:req,event,
      context:{agentId:"agent",subject:agent,value:{effect:setup=>setup()}},resolve,reject}));
    return o.kind==="result"?o.value:"unavailable";
  }};
  const helperEnv={APPROVAL_ERROR_NAME:"ApprovalError",TOOL_ABORTED_BEFORE_DISPATCH:"aborted",toolErrorResult:e=>({error:e,content:[]})};
  const Pipeline=methods(pipe,["get","resolveExecution","createExecution","prepare","serviceAsk","callerCancelled","dispatch","dispatchToolBody"],{
    ...copy,...helperEnv,...names(pipe,["createExecutionToken","approvalDenial","isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult"],helperEnv),
    scopeTarget:()=>viaBatch?agent:undefined,APPROVAL_CANCELLED:"cancelled",APPROVAL_UNAVAILABLE:"unavailable",APPROVAL_REJECTED:"rejected",
    ToolNotFoundError:Error
  });
  const p=new Pipeline(),tool={execute:(args,x)=>{
    assert.equal(x.arguments,args);assert.ok(Object.isFrozen(args)&&Object.isFrozen(args.nested));
    entered.push({token:tokens.indexOf(x.token),tool:x.name,cid:x.callId,args:JSON.stringify(args)});
    return {content:[]};
  }};
  for(const k of ["deferredContexts","contentFinalizers","contentProjectors","cancellationStates"])p[k]=new WeakMap();
  p.concludingExecutions=new WeakSet();p.tools={checkGuards:()=>undefined};p.source={get:()=>tool};
  p.createSuccessResult=(_e,_t,v)=>v;p.normalizeDispatchResult=(_e,v)=>v;p.materializeFinalResult=v=>v;
  const presentation=[{}, {reason:"",displayReason:{en:"review"}},{reason:"review"}];
  p.ctx={get:()=>approval,waterfall:async(_,event,exec,next)=>{
    if(event==="tools/execute")return next();
    assert.equal(event,"tools/pre-execute");tokens.push(exec.token);
    return {kind:"ask",...presentation[tokens.length-1]};
  }};
  if(viaBatch) {
    const ctx=bus();
    ctx.get=()=>approval;
    ctx.sessions={flush:async()=>{}};
    ctx.tools={get:()=>({timeoutMs:50})};
    ctx.on("tools/pre-execute",exec=>{tokens.push(exec.token);return {kind:"ask",...presentation[tokens.length-1]};});
    installTimeout(ctx);
    installCheckpoint(ctx);
    installFence(ctx,{ctx,session:agent.session});
    p.ctx=ctx;
  }
  if(multi)return batchCases.run({answers,execute,p,gw,client,peer,agent,tokens,frames,entered,audits});
  const caps=[],sessions=[],calls=[],controllers=[],objects=[],actions=[],epochs=[];
  const keys=["evt1","evt2","evt3"];
  const stockPlan='(fun _ _ => Waterfall.bundled "dispatch" true (Waterfall.timeoutNext true true true) (Checkpoint.toolNext true false false .ok) false true)';
  function record(term) {
    const name=scope+"trace"+actions.length;
    const prev=actions.at(-1);
    traceDefs.push("private def "+name+" : List (ApprovalLifetime.Action String) := "+
      (prev? prev+" ++ ":"")+"["+term+"]");
    actions.push(name);
    lifetime.observe("((ApprovalLifetime.history "+name+" (fun _ => ⟨0,none⟩)).flatMap (fun (k,e) => "+
      "[k,toString e.epoch,toString e.capture.token,e.capture.callId,e.capture.args])).toArray",
      observed.flatMap(x=>[sessions[x.token],String(epochs[x.token]),String(x.token),x.cid,x.args]));
    if(viaBatch) {
      bodyChecks.observe("((Waterfall.bodies (ApprovalLifetime.history "+name+" (fun _ => ⟨0,none⟩)) "+stockPlan+
        ").flatMap (fun (k,n) => [k,toString n])).toArray",observed.flatMap(x=>[sessions[x.token],String(epochs[x.token])]));
    }
    for (const key of keys) {
      const params=literal(key)+" "+name+" ⟨0,none⟩";
      const pending=gw.pendingRemoteEvents.get(key);
      lifetime.observe("((ApprovalLifetime.entries "+params+").flatMap (fun e => "+
        "[toString e.epoch,toString e.capture.token,e.capture.callId,e.capture.args])).toArray",
        observed.filter(x=>sessions[x.token]===key).flatMap(x=>[String(epochs[x.token]),String(x.token),x.cid,x.args]));
      const final="(ApprovalLifetime.finalState "+params+")";
      lifetime.observe("(("+final+".pending.map (fun t => (toString t.capture.token)::(t.clients.map toString))).getD []).toArray",
        pending?[String(objects.indexOf(pending)),...[...pending.deliveries].map(c=>String(c.fixtureStream))]:[]);
      lifetime.observe("ApprovalLifetime.registrations "+params,sessions.filter(k=>k===key).length);
    }
  }
  client.fixtureStream=0;
  async function start(i) {
    const args={nested:[i,{value:"initial"}]},original=JSON.stringify(args), controller=new AbortController(), signal=controller.signal;
    controllers.push(controller);
    const native={arguments:args,callId:"shared",name:"fixture",signal,agent};
    async function dispatch(exec) {
      prepared.push({token:tokens.indexOf(exec.token),tool:exec.name,cid:exec.callId,args:JSON.stringify(exec.arguments)});
      if(delay && i===1) await held;
      return p.dispatch(exec);
    }
    if(viaBatch) {
      const block={name:native.name,id:native.callId,arguments:original};
      calls.push(execute({calls:[block],signal,agent},{
        executionMode:()=>({kind:"exclusive"}),prepare:input=>p.prepare(input),dispatch,
        complete:async(_exec,slot)=>slot.result
      },()=>1));
    } else {
      calls.push((async()=>{
        const v=await p.prepare(native);
        if(v.kind==="dispatch") await dispatch(v.exec);
      })());
    }
    await immediate();
    const f=frames.at(-1),req=asks[i];assert.ok(f,"expected an outstanding native ask");
    assert.equal(new Set(tokens).size,tokens.length);
    assert.equal(req.signal,signal);assert.equal(req.agent,agent);
    args.nested[1].value="subsequent caller edit";
    const cap=scope+"c"+i,r=scope+"r"+i;caps.push(cap);sessions.push(f.eventId);
    defs.push("private def "+cap+" : Capture String := ⟨\"agent\","+literal("sig"+i)+",\"fixture\",\"shared\","+i+","+literal(original)+"⟩");
    const hints=presentation[i],display=hints.displayReason===undefined?undefined:JSON.stringify(hints.displayReason);
    defs.push("private def "+r+" : Reasons := ⟨"+opts(hints.reason)+","+opts(display)+"⟩");
    const label=(k,v)=>k==="agent"?"agent":k==="signal"?"sig"+i:k==="displayReason"?JSON.stringify(v):v;
    checks.observe("host "+cap+" "+r,flat(req,label));
    assert.deepEqual(Object.keys(f),["type","event","eventId","agentId","request"]);
    assert.equal(f.event,"approval/request");assert.equal(f.agentId,"agent");
    checks.observe("wire "+cap+" "+r,flat(f.request,label));
    const asked=audits.filter(([tag])=>tag==="approval/asked").at(-1)[1];
    checks.observe("audit "+literal(asked.id)+" "+cap+" "+r,flat(asked,label));
    const old=i===1?'(fun k => if k = "evt1" then some '+caps[0]+' else none)':'(fun _ => (none : Option (Capture String)))';
    const offers=i===1?'["evt1","evt2"]':i===2?("["+literal(reuse?"evt1":"evt3")+"]"):'["evt1"]';
    checks.observe("(reserve "+old+" "+offers+").getD \"\"",f.eventId);
    objects.push(gw.pendingRemoteEvents.get(f.eventId));
    epochs.push(sessions.filter(k=>k===f.eventId).length);
    record(".register "+literal(f.eventId)+" ⟨"+cap+",q,st,["+stream+"]⟩");
  }
  async function respond(i,value) {
    const previously=new Set(client.deliveries.values()),n=observed.length;
    const response=await gw.dispatchRpc("answer",{args:{clientId:"client",eventId:sessions[i],outcome:{kind:"result",value}}},peer.signal,peer);
    assert.equal(response.ok,true);
    await immediate();
    record('.reply ⟨"owner","answer",false,some 0,0,'+stream+','+literal(sessions[i])+ '⟩ (.result '+literal(value)+')');
    for(const [j,id] of sessions.entries()){
      const wire="(⟨\"owner\",\"answer\",false,some 0,0,"+stream+","+literal(sessions[i])+"⟩ : Replies.Wire)";
      const term="body "+caps[j]+" q st "+literal(id)+" "+(previously.has(objects[j])?"(some ["+stream+"])":"none")+" "+wire+" (.result "+literal(value)+")";
      const actual=observed.slice(n).filter(x=>x.token===j).flatMap(x=>[x.tool,x.cid,x.args]);
      checks.observe("(("+term+").toList.flatMap (fun c => [c.tool,c.callId,c.args])).toArray",actual);
    }
  }
  await start(0);await start(1);
  if(reconnect) {
    gw.removeRemoteEventClient(client);
    record(".disconnect "+stream);
    stream++;
    client={...client,fixtureStream:stream,deliveries:new Map()};
    gw.remoteEventClients.set(client.id,client);
    for (const [id,pending] of gw.pendingRemoteEvents) {
      gw.deliverRemoteEvent(pending,client);
      record(".deliver "+literal(id)+" "+stream);
    }
  }
  await respond(1,answers[1]);await respond(1,answers[1]);
  await respond(0,answers[0]);release();await immediate();await start(2);
  if(cancel) {
    controllers[2].abort();
    await immediate();
    record(".cancel "+literal(sessions[2])+" "+epochs[2]);
  } else await respond(2,answers[2]);
  await Promise.all(calls);
  if (delay) {
    const trace=actions.at(-1);
    // The scheduler held the first permitted continuation until the second entered.
    const term="(let es := ApprovalLifetime.history "+trace+" (fun _ => ⟨0,none⟩); "+
      "([1,0,2].filterMap (fun (i : Nat) => es[i]?)).flatMap (fun (k,e) => "+
      "[k,toString e.epoch,toString e.capture.token,e.capture.callId,e.capture.args]) |>.toArray)";
    lifetime.observe(term,entered.flatMap(x=>[sessions[x.token],String(epochs[x.token]),String(x.token),x.cid,x.args]));
    assert.deepEqual(entered,[prepared[1],prepared[0],prepared[2]]);
  } else assert.deepEqual(entered,prepared);
  if(viaBatch) {
    const actual="Waterfall.bodies (ApprovalLifetime.history "+actions.at(-1)+" (fun _ => ⟨0,none⟩)) "+stockPlan;
    const ordered=delay?"([1,0,2].filterMap (fun (i : Nat) => es[i]?))":"es";
    bodyChecks.observe("(let es := "+actual+"; ("+ordered+".flatMap (fun (k,n) => [k,toString n])).toArray)",
      entered.flatMap(x=>[sessions[x.token],String(epochs[x.token])]));
  }
  for(let i=0;i<3;i++)assert.deepEqual(audits.filter(([tag,x])=>tag==="approval/decided"&&x.id==="audit"+(i+1)).map(([,x])=>x.outcome),[cancel&&i===2?"cancelled":answers[i]]);
}
(async()=>{
  await schedule([yes,"rejected",yes]);await schedule(["rejected",yes,"rejected"]);await schedule([yes,yes,yes]);
  await schedule([yes,yes,yes],{reuse:true,reconnect:true});
  await schedule([yes,"rejected",yes],{reuse:true,cancel:true});
  await schedule([yes,yes,yes],{delay:true});
  await schedule([yes,"rejected",yes],{viaBatch:true,reuse:true});
  await schedule([yes,yes,yes],{viaBatch:true,delay:true});
  await schedule([yes,yes,yes],{viaBatch:true,multi:true});
  await schedule([yes,"rejected",yes],{viaBatch:true,multi:true});
  console.log("Recorded "+batchCases.write()+" multi-call batch and approval observations.");
  bodyDefs.push(...defs,...traceDefs);
  console.log("Recorded "+bodyChecks.write()+" approved batch-to-native prefix observations.");
  lifetimeDefs.push(...defs,...traceDefs);
  console.log("Recorded "+lifetime.write()+" approval lifetime observations.");
  console.log("Recorded "+checks.write()+" native approval payload, registration and tool-body observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
