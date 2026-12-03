// Normal subscriptions and notifications exercised against the pinned event
// generator, gateway, resource policy, queue and deque, entirely in memory.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {literal:L,oracle}=require("./oracle.cjs");
const {Policy}=require("./gateway-fixture.cjs")(compiler,dsh);
const {gateway,peer,Queue,endpoint}=require("./event-source-fixture.cjs")(compiler,dsh);
const tick=()=>new Promise(r=>setImmediate(r));
const json=x=>"(json "+L(JSON.stringify(x))+")";
const definitions=["open EventFeed Lean","private def json (s : String) := (Json.parse s).toOption.getD Json.null",
  'private def clientView : Option Client → Json | none => Json.null | some c => Json.arr #[toJson c.id,toJson c.peer,toJson c.answers]',
  'private def access (kind : String) (avail : Bool) (ids : List String) (act : String) : Access := {kindNow := kind,available := avail, permissions := fun _ r => if ids.contains (r.id.getD "global") then some [⟨r.kind,Remote.idKey r.id,#[act],false,false,"allow"⟩] else some []}',
  'private def readView : EventFeed.Read → Json | .item v => Json.arr #[toJson "item",v] | .stop => toJson "stop" | .wait => toJson "wait"'];
const check=oracle(out,"EventFeedObservations","EventFeed",definitions);
async function open(g,p,data){
  const carrier=new AbortController();
  const stream=await g.openWireStream(endpoint,data,[],p,carrier.signal,carrier);
  const first=await stream.next();
  assert.equal(first.value.type,"ready");
  const c=g.remoteEventClients.get(first.value.clientId);
  assert.equal(c.peer,p);assert.equal(c.principal,p.principal);
  return {stream,c,carrier};
}
async function subscriptions(){
  for(const role of ["owner","member"])for(const options of [{},{busy:true},{absent:true},{aborted:true},
    {interactions:"observe"},{data:{args:{extra:"summary"}}},{data:{args:[]}},{data:{other:0}}]){
    const {busy=false,absent=false,aborted=false,interactions="answer",data={args:{}}}=options;
    const draws=busy?["one","one","two"]:["one"];
    const g=gateway(draws.slice()),p=peer(role,interactions);
    if(busy)g.remoteEventClients.set("one",{});
    if(absent)g.remoteEvents=undefined;
    if(aborted)p.lifetime.abort();
    let result=null;
    try{
      const {stream,c}=await open(g,p,data);result=[c.id,1,c.answers];
      await stream.return();
      assert.ok(!g.remoteEventClients.has(c.id));
    }catch(e){assert.ok(["gateway/arguments-invalid","gateway/peer-disposed","gateway/interactions-forbidden",
      "gateway/service-unavailable"].includes(e.message),String(e));}
    const term="subscribe (some 1) (fun _ => "+!aborted+") (fun _ => "+L(interactions)+") (fun _ => "+L(role)+") "+
      json(data)+" "+!absent+" "+(busy?'["one"]':"[]")+" ["+draws.map(L).join(",")+"]";
    check.observe("clientView ("+term+") == "+json(result),true);
  }
}
async function broadcast(){
  for(const avail of [false,true])for(const second of ["allow","skip"]){
    const g=gateway(["one","two","three"]), roleNames=["owner","member","member"];
    const peers=roleNames.map(r=>peer(r)), clients=[];
    for(const p of peers)clients.push(await open(g,p,{args:{}}));
    const grants=[[],["a","global"],second==="allow"?["a","b"]:["b"]];
    const policy=new Policy(), action="event:changed";
    policy.policies=new Map(avail?[["member",{policy:{bindings:principal=>{
      const i=peers.findIndex(p=>p.principal===principal);
      assert.notEqual(i,-1);
      return grants[i].map(id=>({role:{actions:[action]},resource:id==="global"?{kind:"global"}:{kind:"session",id}}));
    }}}]]:[]);
    g.ctx.remoteAccess=policy;
    for(const [name,value] of [["changed",undefined],["changed","a"],["changed",["a","b"]],["changed",[]],
      ["changed",null],["changed","b"],["other","a"]]){
      const args=[{summary:name},value??false];
      let reads=0;
      const readers=value===undefined?undefined:{session:(...seen)=>{assert.deepEqual(seen,args);reads++;return value;}};
      g.broadcastRemoteEvent({event:name,args,resources:readers});
      assert.equal(reads,Number(value!==undefined));
      for(const [i,{c}] of clients.entries()){
        const val=c.queue.frames.popFront();
        if(val)assert.equal(val.args,args);
        const readerTerms=value===undefined?"[]":'[("session",.value '+json(value)+')]';
        const term="publication ⟨"+L(c.id)+","+i+","+c.answers+"⟩ (access "+L(roleNames[i])+" "+avail+
          " ["+grants[i].map(L).join(",")+"] "+L(action)+") ⟨"+L(name)+",#["+args.map(json).join(",")+"],"+readerTerms+"⟩";
        check.observe("("+term+").getD Json.null == "+json(val??null),true);
      }
    }
    for(const x of clients)await x.stream.return();
  }
}
async function throughGenerator(){
  for(const grant of [false,true])for(const ended of [false,true])for(const abort of ["none","peer","source","carrier"]){
    const g=gateway(["one"]),p=peer("member"),{stream,c,carrier}=await open(g,p,{args:{}});
    const action="event:changed",policy=new Policy();
    policy.policies=new Map([["member",{policy:{bindings:principal=>{
      assert.equal(principal,p.principal);
      return grant?[{role:{actions:[action]},resource:{kind:"global"}}]:[];
    }}}]]);
    g.ctx.remoteAccess=policy;
    if(ended)c.queue.end();
    g.broadcastRemoteEvent({event:"changed",args:["value"]});
    if(abort==="peer")p.lifetime.abort();
    if(abort==="source")g.remoteEvents.lifetime.abort();
    if(abort==="carrier")carrier.abort();
    let outcome="wait";
    const receive=stream.next().then(row=>{outcome=row.done?"stop":["item",row.value];});
    await tick();
    const term='readPublication ⟨"one",1,false⟩ (access "member" true '+(grant?'["global"]':"[]")+
      ' "event:changed") ⟨"changed",#[toJson "value"],[]⟩ '+ended+' '+ended+' '+(abort!=="none");
    check.observe("readView ("+term+") == "+json(outcome),true);
    carrier.abort();await receive;await stream.return();
    assert.equal(g.remoteEventClients.size,0);
  }
}
async function queues(){
  for(const data of [[],[null],[{note:"local"},2]])for(const closed of [false,true])for(const abort of [false,true]){
    const q=new Queue(), sig=new AbortController(), gen=q.iterate(sig.signal);
    for(const item of data)q.push(item);
    if(closed)q.end();
    if(abort)sig.abort();
    let observed="wait";
    const result=gen.next().then(row=>{observed=row.done?"stop":["item",row.value];});
    await tick();
    check.observe("readView (poll ["+data.map(json).join(",")+"] "+closed+" "+abort+") == "+json(observed),true);
    sig.abort();await result;await gen.return();
  }
}
(async()=>{await subscriptions();await broadcast();await queues();await throughGenerator();console.log("Event feed source observations:",check.write());})()
  .catch(e=>{console.error(e);process.exitCode=1;});
