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
const yes="allowed-once";
const immediate=()=>new Promise(resolve=>setImmediate(resolve));
let run=0;
async function schedule(answers) {
  const scope="sched"+run++,draws=["evt1","evt1","evt2","evt3"];
  let ticket=0;
  const Gateway=methods(gwFile,["startRemoteEvent","deliverRemoteEvent","dispatchRpc","receiveRemoteEventResult",
    "removeRemoteEventDelivery","settleRemoteEvent","cancelRemoteEvent","finishRemoteEvent"],{
    ...gwHelpers,...codecs,...err,randomUUID:()=>{assert.ok(draws.length);return draws.shift();},
    REMOTE_EVENT_RESULT_ENDPOINT:"answer",rpcFailure:e=>({ok:false,error:e}),restoreRemoteEventRejection:()=>Error("fixture")
  });
  const gw=new Gateway(),frames=[],entered=[],tokens=[],asks=[],audits=[];
  const peer={principal:{kind:"owner"},interactions:"answer",signal:new AbortController().signal};
  const client={answers:true,id:"client",peer,deliveries:new Map(),queue:{push:f=>{if(f.type==="waterfall")frames.push(f);}}};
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
    scopeTarget:()=>undefined,APPROVAL_CANCELLED:"cancelled",APPROVAL_UNAVAILABLE:"unavailable",APPROVAL_REJECTED:"rejected",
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
  const caps=[],sessions=[],calls=[];
  async function start(i) {
    const args={nested:[i,{value:"initial"}]},original=JSON.stringify(args), signal=new AbortController().signal;
    const native={arguments:args,callId:"shared",name:"fixture",signal,agent};
    calls.push((async()=>{const v=await p.prepare(native);if(v.kind==="dispatch")await p.dispatch(v.exec);})());
    await immediate();
    const f=frames[i],req=asks[i];assert.ok(f,"expected an outstanding native ask");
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
    const offers=i===1?'["evt1","evt2"]':i===2?'["evt3"]':'["evt1"]';
    checks.observe("(reserve "+old+" "+offers+").getD \"\"",f.eventId);
  }
  async function respond(i,value) {
    const previously=new Set(client.deliveries.keys()),n=entered.length;
    const response=await gw.dispatchRpc("answer",{args:{clientId:"client",eventId:sessions[i],outcome:{kind:"result",value}}},peer.signal,peer);
    assert.equal(response.ok,true);
    await immediate();
    for(const [j,id] of sessions.entries()){
      const wire="(⟨\"owner\",\"answer\",false,some 0,0,0,"+literal(sessions[i])+"⟩ : Replies.Wire)";
      const term="body "+caps[j]+" q st "+literal(id)+" "+(previously.has(id)?"(some [0])":"none")+" "+wire+" (.result "+literal(value)+")";
      const actual=entered.slice(n).filter(x=>x.token===j).flatMap(x=>[x.tool,x.cid,x.args]);
      checks.observe("(("+term+").toList.flatMap (fun c => [c.tool,c.callId,c.args])).toArray",actual);
    }
  }
  await start(0);await start(1);
  await respond(1,answers[1]);await respond(1,answers[1]);
  await respond(0,answers[0]);await start(2);
  await respond(2,answers[2]);await Promise.all(calls);
  for(let i=0;i<3;i++)assert.deepEqual(audits.filter(([tag,x])=>tag==="approval/decided"&&x.id==="audit"+(i+1)).map(([,x])=>x.outcome),[answers[i]]);
}
(async()=>{
  await schedule([yes,"rejected",yes]);await schedule(["rejected",yes,"rejected"]);await schedule([yes,yes,yes]);
  console.log("Recorded "+checks.write()+" native approval payload, registration and tool-body observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
