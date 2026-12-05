// Both queues, subscriptions, policy evaluation, source registration and
// listeners run from the pinned packages. All clients and disk reads are local fixtures.
const assert=require("node:assert/strict"),path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {oracle}=require("./oracle.cjs");
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {gateway,peer,Deque,endpoint}=require("./event-source-fixture.cjs")(compiler,root);
const {Policy}=require("./gateway-fixture.cjs")(compiler,root);
require("./extract-stock-events.cjs")(compiler,root,out);
const read=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
const allowlist=read(file("api/remotes/src/remote-events.ts"),["API_REMOTE_FORWARDED_EVENTS"]);
const src=file("api/remotes/src/index.ts"),gw=file("api/gateway/src/index.ts");
const rc=only(src,n=>ts.isClassDeclaration(n)&&n.name.text==="RemoteEventQueue");
const RemoteEventQueue=load(rc.getText(),"RemoteEventQueue",{Deque,...read(src,["remoteEventSourceEndReason"])});
const {apply}=read(src,["apply","remoteEventSource","assertJsonArgs"],{...allowlist,RemoteEventQueue,homedir:()=>"/offline",
  carrierKeyOf:()=>undefined,...read(file("util/values/src/index.ts"),["hasIntrinsicConstructor","isIntrinsicObjectPrototype","hasPlainArrayPrototype","hasPlainObjectPrototype","enumerableStringKeys","walkJsonValue","isJsonValue"])});
const registration=methods(gw,["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"],{});
const q=JSON.stringify, literalJson=v=>'(js '+q(q(v))+')';
const roles=["owner","member","member","member","member","member","member","unregistered"];
const rows=[[],["global"],["S"],["T"],["S","T"],["global","S","T"],["global","S","T"],[]];
const recordFixture=require("./record-equality-fixture.cjs");
const checks=oracle(out,"StockEventObservations","RecordEquality",[
  ...recordFixture.lean,
  "open Lean StockEvents EventFeed",
  'private def js (s : String) := (Json.parse s).toOption.getD .null',
  'private def slots : List (Client × Bool) := ['+roles.map((r,i)=>'(⟨'+q(String(i))+','+i+','+(r==="owner")+'⟩,'+(i===6)+')').join(',')+']',
  'private def sampled (name : String) (_i : Nat) (peer : EventFeed.Peer) : String × Refusal.Policy :=',
  '  let choices : List (String × List String) := ['+roles.map((r,i)=>'('+q(r)+','+q(rows[i])+')').join(',')+']',
  '  let (role,ids) := choices[peer]?.getD ("unregistered",[]); let action := if peer == 5 then "unrelated" else "event:" ++ name',
  '  (role,if role == "unregistered" then .absent else .installed (ids.map fun id => ⟨if id == "global" then Remote.global else Remote.session id,#[action],none⟩) .absent)',
  'private def visits (name : String) := slots.zipIdx.map fun ((cl,closed),i) => let (kind,p) := sampled name i cl.peer; visitAs cl closed kind p',
  'private def arr (j : Json) := j.getArr?.toOption.getD #[]',
  'private def refs (rows : List (String × String)) : StockEvents.Snapshot String := ⟨rows.map Prod.fst,fun k => rows.lookup k⟩',
  'private def recs (rows : List (String × Tree)) : StockEvents.Snapshot Tree := ⟨rows.map Prod.fst,fun k => rows.lookup k⟩'
]);
const tick=()=>new Promise(resolve=>setImmediate(resolve));
(async()=>{
  const g=gateway(roles.map((_,i)=>String(i))),peers=roles.map(r=>peer(r)),streams=[],clients=[],listeners=new Map();
  let grantName="",dispose;
  for(const k of ["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"])g[k]=registration.prototype[k];
  g.remoteEvents=undefined;
  const policy=new Policy();
  policy.policies=new Map([["member",{policy:{bindings:principal=>{
    const i=peers.findIndex(p=>p.principal===principal);assert.ok(i>=0);
    return rows[i].map(id=>({resource:id==="global"?{kind:id}:{kind:"session",id},role:{actions:[i===5?"unrelated":"event:"+grantName]}}));
  }}}]]);
  g.ctx.remoteAccess=policy;
  apply({typertGateway:g,effect:fn=>{dispose=fn();},on:(name,f)=>{listeners.set(name,f);return ()=>listeners.delete(name);}});
  async function drain(){
    await tick();return clients.map(c=>{const output=[];while(c.queue.frames.size)output.push(c.queue.frames.popFront());return output;});
  }
  async function emit(name,args,waterfall=false){
    grantName=name;
    const callback=listeners.get(name);
    if(waterfall){let next=false;callback({},()=>{next=true;});assert.ok(next);}
    else if(callback)callback(...args);
    const batches=await drain();assert.ok(batches.every(x=>x.length<=1));
    const expected=batches.map(x=>x[0]??null);
    checks.observe('Json.arr ((broadcast '+q(name)+' (arr '+literalJson(args)+') slots (sampled '+q(grantName)+')).map (fun x => x.getD .null)).toArray == '+literalJson(expected),true);
    if(expected[0])assert.deepEqual(expected[0].args,args);
  }
  try{
    for(const p of peers){
      const ctrl=new AbortController(),s=await g.openWireStream(endpoint,{args:{}},[],p,ctrl.signal,ctrl);
      streams.push(s);const c=g.remoteEventClients.get((await s.next()).value.clientId);clients.push(c);
    }
    clients[6].queue.end();
    for(const row of allowlist.API_REMOTE_FORWARDED_EVENTS){
      if(row.mode==="waterfall"){await emit(row.event,[],true);continue;}
      if(!row.resources){await emit(row.event,[{fixture:row.event}]);continue;}
      const summary=row.event==="api-session/added",wrap=v=>summary?{sessionId:v}:v;
      for(const value of ["S","T",["S","T"],["T","T"],[],null,"",19])await emit(row.event,[wrap(value),"remaining"]);
      await emit(row.event,[]);await emit(row.event,[{}]);
    }
    await emit("fixture/unlisted",["S"]);
    assert.throws(()=>listeners.get("commands/change")(undefined),/lossless JSON/);
    assert.ok((await drain()).every(x=>x.length===0));
    // Two reads of the same registered policy during one broadcast may differ.
    const installed=policy.policies.get("member");
    try{
      for(const initial of [false,true]){
        let grant=initial;const consulted=[];
        policy.policies.set("member",{policy:{bindings:principal=>{
          consulted.push(peers.findIndex(p=>p.principal===principal));
          const answer=grant;grant=!grant;
          return answer?[{resource:{kind:"global"},role:{actions:["event:commands/change"]}}]:[];
        }}});
        listeners.get("commands/change")("public");
        const expected=(await drain()).map(batch=>batch[0]??null);
        assert.deepEqual(consulted,[1,2,3,4,5,6]);
        const sample='(fun i peer => let kind := (sampled "commands/change" i peer).1; (kind,'+
          'if kind == "unregistered" then .absent else .installed (if (i % 2 == 1) == '+initial+
          ' then [⟨Remote.global,#["event:commands/change"],none⟩] else []) .absent))';
        checks.observe('Json.arr ((broadcast "commands/change" #[.str "public"] slots '+sample+').map (fun x => x.getD .null)).toArray == '+literalJson(expected),true);
      }
    }finally{policy.policies.set("member",installed);}
    const refName="credentials/reference-updated",recordName="credentials/record-updated";
    const api=file("credentials/credentials/src/index.ts"), local=file("credentials/credentials-local/src/index.ts");
    const brands=read(api,["REF_PATTERN","KEY_SEGMENT_PATTERN","credentialRef","isCredentialRefName","credentialKey","parseCredentialKey"],{brandString:v=>v});
    const req=require("node:module").createRequire(path.join(root,"packages/credentials/credentials-local/package.json"));
    const yaml=process.env.DSH_YAML_ROOT||"yaml";assert.equal(req(path.join(yaml,"package.json")).version,"2.9.0");
    const helpers=read(local,["DOCUMENT_VERSION","describeYamlError","parseCredentialsDocument","parseRefs","parseRecords","asSection","parseRecord",
      "assertFields","parseRecordEnv","assertJsonValue","sameJsonValue"],{...brands,parseDocument:req(yaml).parseDocument});
    const Cred=methods(api,["notifyUpdated","notifyRecordUpdated","fanOut","warnListenerFailure"]);
    let disk;
    const Reconcile=methods(local,["reconcileFromDisk","changedRefs","changedRecords"],{...helpers,...brands,
      assertOwnerOnly:async()=>{},readFile:async()=>disk});
    const term=(obj,encode)=>'['+Object.entries(obj).map(([k,v])=>'('+q(k)+','+encode(v)+')').join(',')+']';
    for(const prefix of ["one","different"]){
      const host=new Cred(),source=new Reconcile();let before={refs:{},records:{}};
      host.ctx={events:{dispatch:(_,args)=>[listeners.get(args[0])]},logger:{warn:e=>{throw e;}}};
      Object.assign(source,{spec:{filename:"nominal.yaml"},isClosed:()=>false,warnIgnoredKeys:()=>{},values:new Map(),records:new Map(),
        notifyUpdated:ref=>host.notifyUpdated(ref),notifyRecordUpdated:key=>host.notifyRecordUpdated(key)});
      const grant=payload=>({kind:"grant",payload}),key=v=>({kind:"api-key",key:v});
      for(const after of [
        {refs:{B:prefix,A:prefix+"a"},records:{"app/login":grant({a:prefix,b:[2]}),"app/api":key(prefix)}},
        {refs:{A:prefix+"a",B:prefix},records:{"app/login":grant({b:[2],a:prefix}),"app/api":key(prefix)}},
        {refs:{B:prefix+"2",C:prefix},records:{"app/login":grant({a:prefix,b:[3]})}},
        {refs:{},records:{}},{refs:{},records:{}}
      ]){
        grantName=refName;
        const oldRecords=Object.fromEntries(source.records);
        disk=q({version:1,...after});await source.reconcileFromDisk();
        const newRecords=Object.fromEntries(source.records);
        const observed=await drain();
        const model=recordFixture([...Object.values(oldRecords),...Object.values(newRecords)]);
        const changes='('+model.bindings+'notices (compareRecord heap) (refs '+term(before.refs,q)+') (refs '+term(after.refs,q)+') (recs '+term(oldRecords,model.tree)+') (recs '+term(newRecords,model.tree)+'))';
        checks.observe('Json.arr (((visits '+q(grantName)+').map fun v => Json.arr (delivered (fun _ => v) '+changes+').toArray).toArray) == '+literalJson(observed),true);
        const owner=observed[0];
        assert.ok(owner.every(f=>[refName,recordName].includes(f.event)&&f.args.length===1));
        before=after;
      }
    }
    console.log("Stock forwarding catalog and credential subscriber observations:",checks.write());
  }finally{for(const s of streams)await s.return();await dispose();}
})().catch(e=>{console.error(e);process.exitCode=1;});
