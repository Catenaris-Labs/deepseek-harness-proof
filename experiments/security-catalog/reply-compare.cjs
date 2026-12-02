// Exercise the result endpoint in memory. Valid wire answers are supplied at
// the codec boundary. The members of a delivery set are stream objects.
const {literal,oracle}=require("./oracle.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,declarations,load}=require("./source-fixture.cjs")(compiler,dsh);
const tree=file("api/gateway/src/index.ts");
class FixtureError extends Error {}
const utils=load(declarations(tree,["assertPeerLive","requireInteractions"]),"({assertPeerLive,requireInteractions})",{TypertGatewayError:FixtureError});
const Gateway=methods(tree,["dispatchRpc","receiveRemoteEventResult","removeRemoteEventDelivery","settleRemoteEvent",
  "cancelRemoteEvent","finishRemoteEvent"],{...utils,TypertGatewayError:FixtureError,REMOTE_EVENT_RESULT_ENDPOINT:"answer",
  parseRemoteEventResultPayload:payload=>payload,rpcFailure:()=>({ok:false}),restoreRemoteEventRejection:()=>Error("fixture")});
const check=oracle(out,"ReplyObservations","Replies");
const assert=require("node:assert/strict");
const pendingTerm=clients=>clients===null?"none":"(some ["+clients.join(",")+"])";
function fixture(initial) {
  const gw=new Gateway();
  const peers=[0,1].map(()=>({principal:{kind:"owner"},interactions:"answer",signal:new AbortController().signal}));
  const clients=peers.map((peer,id)=>({id,peer,deliveries:new Map(),queue:{push(){}}}));
  let output=null;
  gw.remoteEventClients=new Map(clients.map(c=>[c.id,c]));
  gw.pendingRemoteEvents=new Map();
  function add(id,delivery) {
    const p={id,deliveries:new Set(delivery.map(i=>clients[i])),releaseSignal(){},releaseContext(){},
      source:{resolve:o=>{output=o.kind==="next"?"next":"result:"+o.value;},reject:()=>{output="rejected";}}};
    gw.pendingRemoteEvents.set(id,p);
    for(const c of p.deliveries)c.deliveries.set(id,p);
  }
  add("event",initial);add("second",[0,1]);
  const before=id=>{const p=gw.pendingRemoteEvents.get(id);return p ? [...p.deliveries].map(c=>c.id) : null;};
  return async function reply({peer=0,client=0,id="event",kind="owner",mode="answer",aborted=false,answer="result"}) {
    const old=new Map(["event","second"].map(id=>[id,before(id)]));
    const caller=peers[peer];
    const abort=new AbortController(); if(aborted)abort.abort();
    Object.assign(caller,{principal:{kind},interactions:mode,signal:abort.signal});
    output=null;
    const outcome=answer==="result"?{kind:"result",value:"allowed-once"}:{kind:answer};
    await gw.dispatchRpc("answer",{clientId:client,eventId:id,outcome},abort.signal,caller);
    const wire="⟨"+[literal(kind),literal(mode),aborted,client<2?"some "+client:"none",peer,client,literal(id)].join(",")+"⟩";
    const a=answer==="result"?'(.result "allowed-once")':"."+answer;
    for (const [key,prev] of old) {
      const term="(Replies.step "+literal(key)+" "+pendingTerm(prev)+" "+wire+" "+a+")";
      const after=before(key);
      check.observe('('+term+'.1.map (fun cs => cs.map toString) |>.getD ["closed"]).toArray',after===null?["closed"]:after.map(String));
      check.observe('(match '+term+'.2 with | none => "pending-or-ignored" | some .next => "next" | some .rejected => "rejected" '+
        '| some (.result s) => "result:" ++ s)',key===id&&output!==null?output:"pending-or-ignored");
    }
  };
}
(async()=>{
  for (const initial of [[0],[0,1]]) for(const answer of ["result","next","rejected"]) {
    const reply=fixture(initial);
    for(const x of [{aborted:true},{mode:"observe"},{kind:"member"},{client:2},{peer:1,client:0},
      {id:"unknown"},{id:"second",answer:"next"},{answer},{answer},{peer:1,client:1,answer:"next"},{answer}]) await reply(x);
  }
  assert.ok(check.write()>0);
  console.log("Recorded replies for owner/stream identity and pending delivery transitions.");
})().catch(e=>{console.error(e);process.exitCode=1;});
