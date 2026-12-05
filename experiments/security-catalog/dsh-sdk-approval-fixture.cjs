// Drive a registered Web answerer with synthetic, decoded client schedules.
const assert=require("node:assert/strict");

module.exports=function webApproval(compiler,dsh){
  const gateway=require("./approval-gateway-fixture.cjs")(compiler,dsh);
  const feed=require("./event-source-fixture.cjs")(compiler,dsh);
  return async function register(plans,reuseID,guardID){
    let issued=0,audits=0;
    const Gateway=gateway(()=>reuseID?"event-shared":"event-"+ ++issued);
    const {Service}=require("./native-approval-fixture.cjs")(compiler,dsh,()=>undefined,()=>"audit-"+ ++audits);
    const draws=["client-0","client-1","client-2"];
    const gw=feed.gateway(draws),clients=[],streams=[],receipts=[];
    for(const method of Object.getOwnPropertyNames(Gateway.prototype)){
      if(method!=="constructor")gw[method]=Gateway.prototype[method];
    }
    const peer=feed.peer("owner"),member=feed.peer("member"),replacement=feed.peer("owner");
    const peers=new Map([[0,peer],[2,member],[3,replacement]]);
    async function connect(owner){
      const carrier=new AbortController();
      const stream=await gw.openWireStream(feed.endpoint,{args:{}},[],owner,carrier.signal,carrier);
      const first=await stream.next();
      assert.equal(first.value.type,"ready");
      streams.push(stream);
      clients.push(gw.remoteEventClients.get(first.value.clientId));
    }
    for(const owner of [peer,peer,member])await connect(owner);
    const initialClients=clients.slice();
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
      let release;
      const outcome=new Promise((resolve,reject)=>gw.startRemoteEvent({request,event,resolve,reject,
        context:{agentId:request.agent.session.id,subject:request.agent,value:{effect:setup=>{release=setup();return release;}}}})).then(x=>x,()=>({kind:"rejected"}));
      const delivered=clients.flatMap((client,i)=>client.deliveries.size?[i]:[]);
      assert.deepEqual(delivered,[0,1]);
      const frame=await readRequest(streams[0]);
      assert.deepEqual(await readRequest(streams[1]),frame);
      assert.equal(frame.request.callId,request.callId);
      assert.equal(frame.request.toolName,request.toolName);
      const xs=[],history=[],snapshots=[];
      function snapshot(){
        const pending=gw.pendingRemoteEvents.get(frame.eventId);
        snapshots.push({
          active:[...gw.remoteEventClients.values()].map(c=>clients.indexOf(c)),
          pending:pending?[...pending.deliveries].map(c=>clients.indexOf(c)):null
        });
      }
      receipts.push({key:frame.eventId,xs,history,snapshots,delivered});
      snapshot();
      for(const item of plan){
        if(!Array.isArray(item)){
          if(item.tag==="close")await streams[item.object].return();
          if(item.tag==="cancel")release();
          if(item.tag==="open"){
            const current=peers.get(item.peer);
            draws.push(...item.draws);
            const label=clients.length;
            await connect(current);
            assert.equal(draws.length,0);
            if(clients[label].deliveries.has(frame.eventId)){
              assert.deepEqual(await readRequest(streams[label]),frame);
            }
          }
          history.push(item);
          snapshot();
          continue;
        }
        const [who,target,answer,mode]=item;
        const key=target==="self"?frame.eventId:target;
        const payload={clientId:mode==="expired"?"former":clients[who].id,eventId:key,outcome:answer==="next"?{kind:"next"}:{kind:"result",value:answer}};
        const registeredPeer=clients[who].peer;
        const sender=mode&&mode!=="expired"?{...peer,signal:mode==="closed"?AbortSignal.abort():peer.signal,
          interactions:mode==="observe"?"observe":"answer"}:registeredPeer;
        const rpc=await gw.dispatchRpc("answer",{args:payload},sender.signal,sender);
        assert.equal(rpc.ok,!sender.signal.aborted&&sender.interactions==="answer"&&sender.principal.kind==="owner"&&
          gw.remoteEventClients.get(payload.clientId)?.peer===sender);
        xs.push({clientId:payload.clientId,key,answer,aborted:sender.signal.aborted,interactions:sender.interactions,kind:sender.principal.kind,peer:sender===peer?0:sender===member?2:sender===replacement?3:1});
        history.push({tag:"reply",value:xs.at(-1)});
        snapshot();
      }
      assert.equal(gw.pendingRemoteEvents.has(frame.eventId),false);
      const end=await outcome;
      return end.kind==="result"?end.value:"unavailable";
    }};
    return {service,receipts,guardID,clients:initialClients,close:async()=>{for(const stream of streams)await stream.return();}};
  };
};
