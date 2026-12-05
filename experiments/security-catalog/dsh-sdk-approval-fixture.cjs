// Drive a registered Web answerer with synthetic, decoded client schedules.
const assert=require("node:assert/strict");

module.exports=function webApproval(compiler,dsh){
  const gateway=require("./approval-gateway-fixture.cjs")(compiler,dsh);
  const feed=require("./event-source-fixture.cjs")(compiler,dsh);
  return async function register(plans,reuseID,guardID){
    let issued=0,audits=0;
    const Gateway=gateway(()=>reuseID?"event-shared":"event-"+ ++issued);
    const {Service}=require("./native-approval-fixture.cjs")(compiler,dsh,()=>undefined,()=>"audit-"+ ++audits);
    const gw=feed.gateway(["client-0","client-1","client-2"]),clients=[],streams=[],receipts=[];
    for(const method of Object.getOwnPropertyNames(Gateway.prototype)){
      if(method!=="constructor")gw[method]=Gateway.prototype[method];
    }
    const peer=feed.peer("owner"), member=feed.peer("member");
    for(const owner of [peer,peer,member]){
      const carrier=new AbortController();
      const stream=await gw.openWireStream(feed.endpoint,{args:{}},[],owner,carrier.signal,carrier);
      const first=await stream.next();
      assert.equal(first.value.type,"ready");
      streams.push(stream);
      clients.push(gw.remoteEventClients.get(first.value.clientId));
    }
    async function readRequest(stream){
      for(;;){
        const {done,value}=await stream.next();
        assert.equal(done,false);
        if(value.type==="waterfall")return value;
        assert.equal(value.type,"cancel");
      }
    }
    const service=Object.assign(new Service(),{effectivePolicy:()=>"ask",approvalStateOf:()=>({turnOpen:true})});
    service.ctx={waterfall:async(_,event,request)=>{
      const index=receipts.length,plan=plans[index];
      assert.ok(plan);
      const outcome=new Promise((resolve,reject)=>gw.startRemoteEvent({request,event,resolve,reject,
        context:{agentId:request.agent.session.id,subject:request.agent,value:{effect:setup=>setup()}}}));
      const delivered=clients.flatMap((client,i)=>client.deliveries.size?[i]:[]);
      assert.deepEqual(delivered,[0,1]);
      const frame=await readRequest(streams[0]);
      assert.deepEqual(await readRequest(streams[1]),frame);
      assert.equal(frame.request.callId,request.callId);
      assert.equal(frame.request.toolName,request.toolName);
      const xs=[];
      receipts.push({key:frame.eventId,xs,delivered});
      for(const [who,target,answer,mode] of plan){
        const key=target==="self"?frame.eventId:target;
        const payload={clientId:mode==="expired"?"former":clients[who].id,eventId:key,outcome:answer==="next"?{kind:"next"}:{kind:"result",value:answer}};
        const sender=who===2?member:mode&&mode!=="expired"?{...peer,signal:mode==="closed"?AbortSignal.abort():peer.signal,
          interactions:mode==="observe"?"observe":"answer"}:peer;
        const rpc=await gw.dispatchRpc("answer",{args:payload},sender.signal,sender);
        assert.equal(rpc.ok,sender===peer&&mode!=="expired");
        xs.push({clientId:payload.clientId,key,answer,aborted:sender.signal.aborted,interactions:sender.interactions,kind:sender.principal.kind,peer:sender===peer?0:sender===member?2:1});
      }
      assert.equal(gw.pendingRemoteEvents.has(frame.eventId),false);
      const end=await outcome;
      return end.kind==="result"?end.value:"unavailable";
    }};
    return {service,receipts,guardID,clients,close:async()=>{for(const stream of streams)await stream.return();}};
  };
};
