// A real settings/document-updated emit flows through the stock allowlist, host event
// queue, registered gateway, subscriber gate and per-client queue. All peers are in memory.
const assert=require("node:assert/strict");
const {literal:L,oracle}=require("./oracle.cjs");
module.exports=async function run({compiler,root,out,world,sample}) {
  const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {gateway,peer,Deque,endpoint}=require("./event-source-fixture.cjs")(compiler,root);
  const {Policy}=require("./gateway-fixture.cjs")(compiler,root);
  const read=(tree,names,env={})=>load(declarations(tree,names),"{"+names.join(",")+"}",env);
  const src=file("api/remotes/src/index.ts"),gw=file("api/gateway/src/index.ts");
  const events=read(file("api/remotes/src/remote-events.ts"),["API_REMOTE_FORWARDED_EVENTS"]);
  const values=read(file("util/values/src/index.ts"),["walkJsonValue","isJsonValue"]);
  const queue=only(src,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteEventQueue");
  const RemoteEventQueue=load(queue.getText(),"RemoteEventQueue",{Deque,...read(src,["remoteEventSourceEndReason"])});
  const {apply}=read(src,["apply","remoteEventSource","assertJsonArgs"],{...events,...values,RemoteEventQueue,homedir:()=>"/offline"});
  const sourceMethods=methods(gw,["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"],{});
  const definitions=["open HarnessSecurity.SettingsView HarnessSecurity.SettingsNotice HarnessSecurity.EventFeed Lean",
    "def frameWithKey (key : String) (auto : Bool) : Frame := ⟨⟨\"profile\",some key⟩,auto,0,(fun _ => none),(fun _ => none),(fun _ => none)⟩",
    'def accessCase (role kind action : String) : Access := ⟨role,true,(fun _ _ => some [⟨kind,if kind == "global" then "" else "id:test",#[action],false,false,"allow"⟩])⟩',
    'def expectedJson (s : String) := (Json.parse s).toOption.getD Json.null'];
  const checks=oracle(out,"SettingsNoticeObservations","SettingsNotice",definitions);
  for(const rename of [x=>x,x=>"other-"+x]) {
    const w=world(), name="settings/document-updated", eventAction="event:"+name;
    const roles=[["owner","session","settings/describe"],["member","global",eventAction],
      ["member","session",eventAction],["member","global","settings/describe"]];
    const g=gateway(roles.map((_,i)=>"subscriber-"+i)),listeners=new Map();
    for(const name of ["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"])g[name]=sourceMethods.prototype[name];
    g.remoteEvents=undefined;
    const participants=roles.map(([role])=>peer(role)),policy=new Policy();
    policy.policies=new Map([["member",{policy:{bindings:principal=>{
      const i=participants.findIndex(p=>p.principal===principal);
      const [,kind,action]=roles[i];
      return [{role:{actions:[action]},resource:kind==="global"?{kind}:{kind,id:"test"}}];
    }}}]]);
    g.ctx.remoteAccess=policy;
    let dispose;
    apply({typertGateway:g,effect:setup=>{dispose=setup();},on:(event,listener)=>{
      listeners.set(event,listener);return ()=>listeners.delete(event);
    }});
    const emit=w.forms.ownerContext.emit;
    w.forms.ownerContext.emit=(event,...args)=>{emit(event,...args);listeners.get(event)(...args);};
    const streams=[], clients=[];
    try{
      for(const p of participants){
        const carrier=new AbortController();
        const stream=await g.openWireStream(endpoint,{args:{}},[],p,carrier.signal,carrier);
        const ready=await stream.next();
        streams.push(stream);clients.push(g.remoteEventClients.get(ready.value.clientId));
      }
      const frames=[],packets=roles.map(()=>[]);
      for(const read of [[rename("one"),true],[rename("one"),true],[rename("two"),true],
        [rename("two"),false],undefined,undefined,[rename("two"),false]]) {
        w.input(read?sample(read[0],"base","user",read[0],read[1]):{active:false,headers:{}});
        frames.push(read?"some (frameWithKey "+L(read[0])+" "+read[1]+")":"none");
        w.host.describe();
        await new Promise(resolve=>setImmediate(resolve));
        clients.forEach((c,i)=>{while(c.queue.frames.size)packets[i].push(c.queue.frames.popFront());});
      }
      roles.forEach(([role,kind,action],i)=>{
        const c=clients[i],ac="(accessCase "+[role,kind,action].map(L).join(" ")+")";
        const trace="deliveries ⟨"+L(c.id)+","+i+","+c.answers+"⟩ (List.replicate "+frames.length+" "+ac+") (history none ["+frames.join(",")+"])";
        checks.observe("Json.arr ("+trace+").toArray == expectedJson "+L(JSON.stringify(packets[i])),true);
      });
    } finally {
      for(const stream of streams)await stream.return();
      await dispose();
    }
    assert.equal(listeners.size,0);
  }
  console.log("Stock settings subscriber histories:",checks.write());
};
