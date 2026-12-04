const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const {oracle,literal:L}=require("./oracle.cjs");
const {z,ui,utils,Remote,remoteMethods,TypertGatewayError,RemoteError,gatewayFns,Gateway:Base}=require("./gateway-runtime-fixture.cjs")(compiler,root);
const {Policy}=require("./gateway-fixture.cjs")(compiler,root);
const {peer}=require("./event-source-fixture.cjs")(compiler,root);
const gw=file("api/gateway/src/index.ts"),reg=file("preset/agent-preset-registry/src/index.ts");
const get=(t,names,env={})=>load(declarations(t,names),"({"+names.join(",")+"})",env);
const strictDescriptor=require("./preset-switch-descriptor.cjs")(root,z);
const scope=file("core/scope/src/index.ts"),parentMap=new WeakMap();
const native=get(scope,["linkScopeParent","scopeParentOf","bindScopeParent"],{scopeParents:parentMap});
const list=["select","mount","recompose","retain","bind","join","generationFor","collect"];
const body=list.map(k=>only(reg,n=>ts.isMethodDeclaration(n)&&n.name.text===k).getText()).join("\n");
const emitted=ts.transpileModule("class Registry {"+body+"}",{compilerOptions:{target:ts.ScriptTarget.ES2022,experimentalDecorators:false}}).outputText;
const scopeOf=c=>c.key;
const linkObservers=new WeakMap();
function observedBind(key,parent) {
  const binding=native.bindScopeParent(key,parent);
  linkObservers.get(key)?.(parent);
  return {rebind(next){binding.rebind(next);linkObservers.get(key)?.(next);}};
}
const Registry=Function("Remote","RemoteError","scopeOf","scopeParentOf","bindScopeParent",emitted+"\nreturn Registry")(Remote,RemoteError,scopeOf,native.scopeParentOf,observedBind);
const access=get(file("api/gateway/src/access.ts"),["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]);
const Gateway=methods(gw,["invoke","prepareInvocation","resourceReaders","resolveParameter"],{...gatewayFns,...access,...get(gw,["EMPTY_ASYNC_ITERABLE","SRC_JSON_CODEC"]),remoteMethods,TypertGatewayError,RemoteError,remoteErrorOf:()=>undefined,NEVER_ABORTED_SIGNAL:new AbortController().signal});
Object.setPrototypeOf(Gateway.prototype,Base.prototype);
const rawAgent=file("core/agent/src/index.ts");
const lookup=only(rawAgent,n=>ts.isCallExpression(n)&&n.expression.getText()==="typeCtx.typert.lookups.register").arguments[1].getText();
const Lookup=load("class Lookup { provider(){return "+lookup+"} }","Lookup");
const Agents=methods(rawAgent,["get","turnBoundaryOf"],{});
const boundary=file("core/agent/src/projection.ts"), bp=decl(boundary,"turnBoundaryProjectionDefinition");
const preset=decl(file("preset/agent-preset-registry/src/session.ts"),"agentPresetProjectionDefinition");
function props(node){while(!ts.isObjectLiteralExpression(node))node=node.initializer??node.expression;return node.properties;}
function projector(n){const p=props(n);return load("const project={"+p.filter(x=>["init","apply"].includes(x.name?.text)).map(x=>x.getText()).join(",")+"};","project");}
const boundaryProjection=projector(bp),presetProjection=projector(preset);
const {resolveSessionResource}=get(file("api/session-controller/src/session-resource.ts"),["resolveSessionResource"]);
const checks=oracle(out,"PresetSwitchObservations","PresetSwitch",[
  "open PresetSwitch DelegationPreset Lean",
  "def effectIds : PresetSwitch.Effect → Array String | .parentLink s g => #[\"link\",toString s,toString g] | .journal s n => #[\"journal\",toString s,n]",
  "def summary (r : PresetSwitch.Result) := (r.effects.map effectIds).toArray.push (r.value.toList.toArray)",
  "def groupIds (order : Bool) (sid name : String) := ((Remote.callResources (groups order sid name)).map (fun rs => (rs.map (fun r => (r.kind::r.id.toList).toArray)).toArray)).toList.toArray",
  "def env (live owner available grant present order : Bool) : PresetSwitch.Env := ⟨live,owner,available,order,fun _ _ => some (if grant then [⟨\"session\",\"id:S\",#[action],false,false,\"allow\"⟩] else []),fun id=>if present && id == \"S\" then some ⟨7,17,27⟩ else none⟩",
  "def queueEnv (o : Nat) : PresetSwitch.Env := {(env true true true true true false) with lookup := fun _=>some ⟨o,o+10,o+20⟩}",
  "def dummy : Read := ⟨{},some 41,some 31,none,[⟨some 1,some 1,some 41,false⟩],some 31,true,true,true,(fun _=>\"standard\"),.returned⟩",
  "def queueSummary (events : List PresetSwitch.Message) := Id.run do",
  "  let s := events.foldl (PresetSwitch.advance (fun _=>\"S\") \"S\") {}",
  "  let ids := fun (ts : List Ticket) => (ts.map (·.captured.objectId)).toArray",
  "  return #[ids s.accepted,ids (s.finished.map Completed.ticket ++ s.active.toList),ids s.active.toList,ids (s.finished.map Completed.ticket)]",
  "def twoQueued (between : List Event) (failure : Bool) := Id.run do",
  "  let r : Request := ⟨\"S\",\"standard\"⟩",
  "  let a : Agent := ⟨7,17,27⟩",
  "  let t := PresetSwitch.select r a {dummy with append := if failure then .beforeFailure else .returned}",
  "  let q := {dummy with boundary := between.foldl project {}, joined := some 41, atBind := some 41, projected := t.value}",
  "  return #[t.value.toList.toArray,(PresetSwitch.select r a q).value.toList.toArray,(PresetSwitch.select r ⟨8,18,28⟩ dummy).value.toList.toArray]",
]);
const opt=x=>x===undefined?"none":"(some "+(typeof x==="string"?L(x):x)+")";
function setup(o,notices=[],pause) {
  const r=new Registry(),effects=[],g=new Gateway(),agents=new Agents();
  const sess={id:"S",events:[],append(type,data){if(o.append==="beforeFailure")throw Error("append");
    assert.equal(type,"agent-preset/selected");effects.push(["journal","17",data.agentPreset]);this.events.push({type,data});
    if(o.append==="afterFailure")throw Error("post-append");}};
  const a={id:"S",ctx:{key:{id:27},effect(fn){fn();}},session:sess};
  agents.store=new Map(o.present?[["S",{agent:a}]]:[]);
  agents.turnBoundaryProjectionHandle={stateOf(s){notices.push("check");return s.events.reduce(boundaryProjection.apply,boundaryProjection.init());}};
  r.owner={agents,emit(){notices.push("notify");if(!o.after)throw Error("notice");},logger:{warn(){throw Error("warning failed");}}};
  r.agentPresetProjectionHandle={stateOf(s){return s.events.reduce(presetProjection.apply,presetProjection.init({agentPreset:o.logged}));}};
  r.generations=new Map();r.bindings=new WeakMap();r.definitions=new Map();r.switches=new Map();
  const generation=(id,name)=>({key:{id},users:0,mount:{presetId:name},scope:{dispose(){}},retired:false});
  const old=generation(31,"old"),target=generation(41,"standard");
  for(const gen of [old,target])r.generations.set(gen.key,gen);
  if(o.current)r.definitions.set("standard",{generation:target});
  const base=o.same?target:old;
  if(!o.newBinding)r.join(a.ctx,a.ctx.key,base);
  linkObservers.set(a.ctx.key,key=>effects.push(["link","27",String(key.id)]));
  if(o.noScope)delete a.ctx.key;
  if(o.cycle)native.bindScopeParent(target.key,a.ctx.key);
  if(o.lock==="open")sess.events.push({type:"turn/start",seq:1,data:{turn:1}});
  if(o.lock==="finished")sess.events.push({type:"turn/start",seq:1,data:{turn:1}},{type:"turn/end",seq:2});
  r.diagnostic=async rec=>{notices.push("diagnostic");if(pause)await pause();
    if(o.replace && rec.generation===target){
      const next=generation(42,"standard");r.generations.set(next.key,next);r.definitions.set("standard",{generation:next});
    }
    return o.broken?"bad":undefined;};
  const lookCalled=[];
  const lookupOwner=Object.assign(new Lookup(),{get(id){lookCalled.push(id);return agents.get(id);}});
  const provider={key:"agent",...lookupOwner.provider()};
  r.typertRemote={namespace:"agentPresets",serviceKey:"agentPresets",service:r};
  const defs=[{kind:"session",resolve:resolveSessionResource},{kind:"workspace",field:"workspaceId"}];
  const actor=peer(o.owner?"owner":"member");const pol=new Policy();
  pol.policies=new Map(o.available?[["member",{policy:{bindings:()=>o.grant?[{resource:{kind:"session",id:"S"},role:{actions:["agentPresets/select"]}}]:[]}}]]:[]);
  pol.report=()=>{};
  const getService=()=>r;
  g.ctx={get:getService,reflect:{props:{agentPresets:{type:"service"}}},extend:()=>({get:getService}),remoteAccess:pol,
    typert:{local:{get:ep=>o.strict&&ep==="agentPresets/select"?strictDescriptor:undefined,hasSeen:()=>false},resources:{entries:()=>o.order?defs.slice().reverse():defs},lookups:{get:()=>provider,definitions:()=>[provider]}}};
  const descriptor=g.resolveDescriptor("agentPresets","select","agentPresets/select");
  assert.equal(descriptor.result.mode,o.strict?"strict":"src-json");
  assert.deepEqual(descriptor.parameters.map(p=>[p.wire,p.source]),[["agentId","lookup"],["agentPreset","json"]]);
  return {g,actor,descriptor,r,a,old,target,effects,notices,lookCalled,agents,run:async(sid="S",name="standard")=>{
    const wire={agentId:sid,agentPreset:name},signal=new AbortController().signal;
    const res=access.callResources(g.ctx.typert,g.resourceReaders(descriptor),descriptor,wire,signal);
    checks.observe("groupIds "+o.order+" "+L(sid)+" "+L(name),res?[res.map(v=>[v.kind,v.id])]:[]);
    try{return await g.invoke({namespace:"agentPresets",method:"select",args:wire,peer:actor,signal});}
    catch(error){if(!(error instanceof Error)||error instanceof ReferenceError||error instanceof TypeError)throw error;return undefined;}
  }};
}
const defaults={owner:false,available:true,grant:true,order:false,present:true,current:true,same:false,after:true,broken:false,lock:"blank",append:"returned"};
async function test(o,sid="S"){
  for(const strict of [false,true])await testOne({...o,strict},sid);
}
async function testOne(o,sid){
  const f=setup(o),value=await f.run(sid);
  const b=o.lock==="blank"?"⟨none,0⟩":o.lock==="open"?"⟨some 1,1⟩":"⟨none,1⟩";
  const at=!o.current?"[]":o.replace?"[⟨some 1,some 2,some 41,false⟩,⟨some 2,some 2,some 42,false⟩]":"[⟨some 1,some 1,some 41,"+o.broken+"⟩]";
  const previous=opt(o.newBinding||o.noScope?undefined:o.same?41:31);
  const q="(⟨"+[b,opt(o.current?41:undefined),previous,opt(o.logged),at,previous,!o.noScope,!o.cycle,o.after,'(fun _=>"standard")',"."+o.append].join(",")+"⟩ : Read)";
  const e="(env true "+[o.owner,o.available,o.grant,o.present,o.order].join(" ")+")";
  const term="PresetSwitch.web "+e+" ⟨"+L(sid)+",\"standard\"⟩ (fun _=>"+q+")";
  checks.observe("summary ("+term+")",[...f.effects,value===undefined?[]:[value]]);
  if(!o.owner && (!o.grant||!o.available||sid!=="S"))assert.deepEqual(f.lookCalled,[]);
}
const seatTree=file("client/ui-agent-preset/src/client/seat-store.ts");
const Seat=methods(seatTree,["apply","clearStage"],get(seatTree,["UNCHANGED","presetOf"]));
const Browser=methods(ui,["invoke","prepareInvocation"],utils);
const rpcSchema=get(file("client/connection/src/rpc-schema.ts"),["rpcIdSchema","clientRequestSchema"],{z});
const hostTree=file("client/connection/src/rpc-host.ts");
const {rpcFetchHandler}=get(hostTree,["ENDPOINT_SEGMENT_PATTERN","endpointFromPath","rpcFetchHandler","invalidEnvelopeResponse","errorResponse","fullResponse"],
  {...rpcSchema,INVALID_REQUEST_RPC_ID:"invalid",brandString:v=>v});
const {createWebConnectionRpc}=get(file("client/connection/src/client/rpc.ts"),
  ["CHANNEL_PATTERN","ENDPOINT_SEGMENT_PATTERN","isRecord","parseConnectionResponse","assertTarget","createWebConnectionRpc"],
  {brandString:v=>v,randomUuid:()=>"preset-switch-fixture"});
async function testSeat(strict,overrides){
  const o={...defaults,strict,...overrides},f=setup(o),forced=o.name==="unset",absent=o.absent===true;
  const stage=forced?undefined:"standard",sid=absent?undefined:"S",shown=o.shown,blank=o.uiBlank!==false;
  const seat=new Seat(),browser=new Browser(),invoked=[],wire=[];
  const handler=rpcFetchHandler("/api",f.g.dispatchRpc.bind(f.g));
  const rpc=createWebConnectionRpc(async(route,init)=>{
    assert.equal(route,"api/agentPresets/select");
    const packet=JSON.parse(init.body);
    assert.equal(packet.method,"agentPresets/select");
    wire.push([packet.payload.args.agentId,packet.payload.args.agentPreset]);
    return handler.fetch(new Request("http://localhost/"+route,init),f.actor);
  });
  browser.ownerCtx={get:()=>({rpc})};
  const mount={abort:new AbortController(),active:true},snap={busy:!!o.busy,options:[]};
  Object.assign(seat,{store:{getSnapshot:()=>snap},staged:{id:stage},fallback:"standard",
    set:patch=>Object.assign(snap,patch),currentSession:()=>absent?undefined:{id:sid,blank,projectionValues:{agentPreset:shown}},
    ctx:{remote:{agentPresets:{select:(id,name)=>{invoked.push([id,name]);return browser.invoke(f.descriptor,undefined,mount,{},[id,name]);}}}}});
  const status=await seat.apply();
  assert.deepEqual(wire,invoked);
  const call="(seatRequest "+[!!o.busy,opt(stage),opt(sid),blank,opt(shown)].join(" ")+")";
  checks.observe("("+call+".map (fun r=>#[r.sid,r.name])).toList.toArray",wire);
  const result=wire.length===0?(absent && !forced && !o.busy?"staged":"unchanged"):
    o.grant&&o.lock==="blank"?"applied":"refused";
  assert.equal(status.kind,result);
  const term="("+call+".map (fun r=>PresetSwitch.web (env true false true "+o.grant+" true false) r (fun _=>{dummy with boundary := "+
    (o.lock==="open"?"⟨some 1,1⟩":"{}")+"}))).getD {}";
  checks.observe("(("+term+").effects.map effectIds).toArray",f.effects);
}

function deferred(){
  let resolve;
  const promise=new Promise(r=>{resolve=r;});
  return {promise,resolve};
}
async function concurrent(strict,turnArrives,firstAppendFails) {
  const stalled=deferred(),resume=deferred(),submitted=[deferred(),deferred(),deferred()];
  let waiting=true;
  const o={...defaults,strict,owner:true};
  const f=setup(o,[],async()=>{if(waiting){waiting=false;stalled.resolve();await resume.promise;}});
  const queue=[],started=[],finished=[],ops=[],labels=new Map();
  let running,settlingObject=7;
  labels.set(f.a.session,7);
  const checkState=()=>{
    const live=running===undefined?[]:[running];
    checks.observe("queueSummary ["+ops.join(",")+"]",[queue.slice(),started.slice(),live,finished.slice()]);
  };
  const map=f.r.switches=new Map();
  map.set=function(key,value){
    assert.equal(key,"S");
    const label=settlingObject;
    queue.push(label);
    ops.push("(.submit (queueEnv "+label+") ⟨\"S\",\"standard\"⟩)");
    checkState();
    value.then(()=>{
      assert.equal(running,label);
      finished.push(label);running=undefined;
      ops.push("(.settle dummy)");checkState();
    });
    submitted[queue.length-1].resolve();
    return Map.prototype.set.call(this,key,value);
  };
  const read=f.agents.turnBoundaryProjectionHandle.stateOf;
  f.agents.turnBoundaryProjectionHandle.stateOf=s=>{
    assert.equal(running,undefined);
    running=labels.get(s);assert.ok(running!==undefined);
    started.push(running);ops.push(".beginTurn");checkState();
    return read(s);
  };
  const first=f.run();await stalled.promise;
  // This request resolves the old object and waits on the first request.
  const second=f.run();await submitted[1].promise;
  // The next request resolves a distinct object with the same SessionId.
  const session={id:"S",events:[],append(type,data){this.events.push({type,data});}};
  const replacement={id:"S",session,ctx:{key:{id:28},effect(fn){fn();}}};
  labels.set(session,8);f.agents.store.set("S",{agent:replacement});
  settlingObject=8;
  const third=f.run();await submitted[2].promise;
  if(turnArrives)f.a.session.events.push({type:"turn/start",seq:2,data:{turn:1}});
  if(firstAppendFails){
    const append=f.a.session.append;
    f.a.session.append=function(...args){this.append=append;throw Error("append");};
  }
  resume.resolve();
  const result=await Promise.all([first,second,third]);
  const expectedFirst=firstAppendFails?undefined:"standard",expectedSecond=turnArrives?undefined:"standard";
  assert.deepEqual(result,[expectedFirst,expectedSecond,"standard"]);
  assert.deepEqual(started,[7,7,8]);assert.deepEqual(finished,started);assert.equal(map.size,0);
  assert.equal(f.r.generationFor(f.a.ctx),f.target);
  assert.equal(f.r.generationFor(replacement.ctx),f.target);
  assert.equal(session.events.filter(e=>e.type==="agent-preset/selected").length,1);
  const signalTurn=turnArrives?"[Event.start 2 1]":"[]";
  const resultTerm="twoQueued "+signalTurn+" "+firstAppendFails;
  checks.observe(resultTerm,result.map(v=>v===undefined?[]:[v]));
}

(async()=>{
  for(const strict of [false,true])for(const change of [{},{grant:false},{lock:"open"},{shown:"standard"},{name:"unset"},{busy:true},{absent:true},{uiBlank:false}])await testSeat(strict,change);
  for(const strict of [false,true])for(const started of [false,true])for(const fail of [false,true])await concurrent(strict,started,fail);
  for(const order of [false,true]){
    for(const owner of [false,true])for(const grant of [false,true])for(const available of [false,true])
      await test({...defaults,order,owner,grant,available});
    for(const lock of ["blank","open","finished"])for(const same of [false,true])for(const logged of [undefined,"standard"])
      await test({...defaults,order,lock,same,logged});
  }
  for(const current of [false,true])for(const broken of [false,true])for(const after of [false,true])for(const append of ["beforeFailure","afterFailure","returned"])
    await test({...defaults,current,broken,after,append});
  for(const sid of ["","unregistered"])for(const owner of [false,true])await test({...defaults,owner},sid);
  for(const extra of [{newBinding:true},{newBinding:true,cycle:true},{cycle:true},{newBinding:true,noScope:true},{replace:true},{replace:true,same:true}])
    await test({...defaults,...extra});
  await test({...defaults,present:false});
  console.log("Preset switch gateway and registry observations: "+checks.write());
})().catch(err=>{console.error(err);process.exitCode=1;});
