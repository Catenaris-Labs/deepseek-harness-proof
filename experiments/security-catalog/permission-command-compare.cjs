// Invoked by preset-compare so the actual preset service, writes, gateway and
// resource policy are shared by the typed set and slash-command paths.
module.exports=async function compare({compiler,dsh,out,fixture,catalog,defaults,bundle,termState,eventWire,initial}){
  const assert=require("node:assert/strict");
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {literal,oracle}=require("./oracle.cjs");
  const {Gateway,Policy,FixtureError}=require("./gateway-fixture.cjs")(compiler,dsh);
  const cmd=file("interaction/commands/src/index.ts"),preset=file("interaction/permission-presets/src/index.ts");
  const approval=file("interaction/user-approval/src/index.ts"),agents=file("core/agent/src/index.ts");
  const getter=only(agents,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="get"&&n.body.getText().includes("this.store.get(id)?.agent"));
  const put=only(agents,n=>ts.isCallExpression(n)&&n.expression.getText()==="typeCtx.typert.lookups.register");
  const entry=only(agents,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="enter"&&n.body.getText().includes("agent.session.id"));
  const agentLookup=load("class R {"+getter.getText()+"; "+entry.getText()+"; provider(){return "+put.arguments[1].getText()+";}}","R",{scopeTarget:x=>x});
  const Params=methods(file("api/gateway/src/index.ts"),["resolveParameter"],{decode:(_,x)=>x,TypertGatewayError:FixtureError});
  const registration=only(preset,n=>ts.isCallExpression(n)&&n.expression.getText()==="commandCtx.commands.register").arguments[0];
  const handler=registration.properties.find(p=>p.name.text==="handler").initializer;
  const installed=load("function install(){return "+handler.getText()+";}","install");
  const names=["parseCommand","withAbort","abortError","normalizeResult","renderThrown","cancellationOf"];
  const env=load(declarations(cmd,names),"({"+names.join(",")+"})");
  const Cmd=methods(cmd,["execute","mintCommandId","appendLifecycle","settleThrown"],{...env,
    NO_ATTACHMENTS:[],Remote:()=>{},brandString:x=>x});
  const approvalNames=["setApprovalPolicy","APPROVAL_POLICIES","POLICY_NOTICE_NAMES"];
  const setters=load(declarations(approval,approvalNames),"({"+approvalNames.join(",")+"})");
  const Approval=methods(approval,["setPolicy"],{...setters,createUserMessage:x=>x});
  const defs=["open WebPermissionCommand Presets Remote"];
  const checks=oracle(out,"CommandObservations","WebPermissionCommand",defs);
  const string=s=>s.match(/[\u0000-\u001f]/u)?"(String.ofList ["+Array.from(s,c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])":literal(s);
  let count=0;
  async function sample(line,opt={}){
    const {owner=false,validResource=true,canSet=false,limit=3,online=true,installedHere=true,
      startOK=true,attached=false,admit=true,auto=false,injectFails=false,endFails=false,
      cancel=false,rawPolicy,cond=false}=opt;
    const before=opt.before??initial;
    const f=fixture(before,auto,admit,limit);
    const target=opt.sid??"target";
    f.session.id=target;
    const other=target==="target"?"other":"target";
    const neighbour={id:other,append(){throw new Error("write to adjacent session");}};
    const identities=new WeakMap([[f.session,target==="target"?7:8],[neighbour,target==="target"?8:7]]);
    const committed=[];
    const runtime=new Cmd(), reg=new agentLookup(), svc=new Approval(), audit=[];
    const obj={session:f.session, id:f.session.id,inject(){if(injectFails)throw new Error("fixture notice failure");}};
    reg.store=new Map();
    reg.enter({id:other,session:neighbour});
    if(online)reg.enter(obj);
    assert.throws(()=>reg.enter({id:"wrong",session:f.session}),/does not match/);
    const append=f.session.append.bind(f.session);
    f.session.append=function(type,data){
      const receiver=identities.get(this);
      assert.notEqual(receiver,undefined);
      if(type==="command/run"||type==="command/done"){
        if((type==="command/run"&&!startOK)||(type==="command/done"&&endFails))throw Error("fixture lifecycle failure");
        audit.push([type,data,receiver]);return {seq:audit.length};
      }
      const value=append(type,data);
      committed.push([String(receiver),type,data.preset??data.mode??data.policy]);
      return value;
    };
    svc.effectivePolicy=()=>rawPolicy??f.state().approval??defaults.approval;
    f.service.ctx.approval.setPolicy=(agent,p)=>svc.setPolicy(agent,p);
    Object.defineProperty(f.service,"names",{get:()=>[...Object.keys(f.service.presets),...(auto?["auto"]:[])]});
    const command={definition:{handler:installed.call(f.service),input:{hint:"<preset>"}}};
    runtime.view=a=>{assert.equal(a,obj);return new Map(installedHere?[["permission",command]]:[]);};
    runtime.commandSeq=0;runtime.instanceToken="fixture";runtime.ctx={logger:{warn(){}}};
    const gate=new Gateway(), policy=new Policy(), principal={kind:owner?"owner":"member"};
    const endpoint="commands/execute", action=canSet?"permissionPresets/set":endpoint;
    const bound={kind:"session",id:validResource?target:other};
    const bindings=[{resource:bound,role:{actions:[action]},...(cond?{condition:({args})=>({kind:args.line===line&&line==="/permission read-only"?"allow":"deny"})}:{})}];
    policy.policies=new Map([["member",{policy:{bindings:()=>bindings}}]]);
    const codec={mode:"strict",typeSymbol:"@deepseek-ai/dsh-session/types#SessionId"};
    const descriptor={namespace:"commands",method:"execute",implementation:"execute",service:"commands",
      parameters:[{name:"agent",wire:"agentId",source:"lookup",lookup:"agent",codec},{name:"line",wire:"line",source:"json"},
        {name:"submittedAttachments",wire:"submittedAttachments",source:"json"}],cancellation:{},invocation:{kind:"service"}};
    const ctx={get:()=>runtime,extend:()=>ctx};
    gate.ctx={typert:{lookups:{get:()=>reg.provider()},resources:{entries:()=>[]}},remoteAccess:policy};
    gate.resolveDescriptor=()=>descriptor;gate.resolveReceiverContext=async()=>ctx;gate.resourceReaders=()=>undefined;
    gate.resolveParameter=Params.prototype.resolveParameter;
    const ctl=new AbortController();if(cancel)ctl.abort();
    try{await gate.invoke({namespace:"commands",method:"execute",args:{agentId:target,line,submittedAttachments:attached?[{}]:[]},
      peer:{principal},signal:ctl.signal});}catch(error){
      // Only known business errors/failures belong to a negative observation.
      if(!(error instanceof FixtureError)&&error!==ctl.signal.reason&&
        !/fixture (lifecycle failure|notice failure|append refused|auto gate)/.test(String(error)))throw error;
    }
    const term="sample"+count++;
    const state=termState(before);
    const policyTerm='(fun _ _ _ => some [⟨"session",idKey (some '+literal(bound.id)+'),#['+literal(action)+'],'+
      [cond,false,literal(cond&&line!=="/permission read-only"?"deny":"allow")].join(",")+'⟩])';
    const sessionBinding=(sid,identity)=>'some ⟨'+literal(sid)+','+identity+',⟨'+state+','+state+'⟩,'+literal(rawPolicy??before.approval??defaults.approval)+'⟩';
    const live='(fun sid => if sid = '+literal(target)+' ∧ '+online+' = true then '+sessionBinding(target,identities.get(f.session))+
      ' else if sid = '+literal(other)+' then '+sessionBinding(other,identities.get(neighbour))+' else none)';
    const config='⟨'+[owner,true,"[]","[]",live,policyTerm,catalog,bundle(defaults),auto,admit,installedHere,cancel,startOK,attached,limit].join(",")+'⟩';
    defs.push('private def '+term+' := trace '+config+' ⟨'+literal(target)+','+string(line)+'⟩');
    const run=audit.find(([type])=>type==="command/run");
    if(run){assert.equal(run[1].name,"permission");assert.deepEqual(run[1].source,{kind:"user"});}
    const start=run?'some ('+run[2]+','+string(run[1].args)+')':'none';
    checks.observe('('+term+'.start == '+start+')',true);
    const expected=run?'(Lean.Json.parse '+string(JSON.stringify(run[1]))+').toOption':"none";
    checks.observe('('+term+'.start.map (fun item => WebPermissionData.start "cmd-fixture-1" Pure.permissionCommandName item.2) == '+expected+')',true);
    checks.observe('('+term+'.edits.map (fun (obj,e) => #[toString obj] ++ ('+eventWire+') e)).toArray',
      committed);
    checks.observe('((('+term+'.edits.map Prod.snd).foldl applyEvent '+state+') == '+termState(f.state())+')',true);
    return {start:run?.[1],committed};
  }
  for(const line of ["/permission","/permission  ","/permission read-only","/permission workspace-write",
    "/permission danger-full-access","/permission auto","/permission unknown","/permission\tread-only  ","/permission\nread-only",
    "/permission \u00a0read-only\ufeff","/permission\u00a0read-only","/permission-other read-only"," /permission read-only"])
    await sample(line);
  for(const opts of [{owner:true,canSet:true},{canSet:true},{validResource:false},{online:false},{installedHere:false},
    {attached:true},{startOK:false},{endFails:true},{injectFails:true},{cancel:true},{limit:0},{limit:1},{limit:2},
    {rawPolicy:"never"},{cond:true}])await sample("/permission danger-full-access",opts);
  for(const sid of ["other","target"]){
    await sample("/permission read-only",{sid,cond:true});
    await sample("/permission read-only",{sid,owner:true});
    await sample("/permission read-only",{sid,validResource:false});
  }
  const auditForMember=await sample("/permission read-only");
  const auditForOwner=await sample("/permission read-only",{owner:true});
  assert.ok(auditForMember.committed.length>0);
  assert.deepEqual(auditForMember,auditForOwner);
  for(const opts of [{before:{preset:"read-only",sandbox:"read-only",approval:"ask",seeded:true}},
    {before:{preset:"workspace-write",sandbox:"workspace-write",approval:"never",seeded:false}},
    {before:{preset:"danger-full-access",sandbox:"danger-full-access",approval:"never",seeded:true},limit:2}])
    await sample("/permission read-only",opts);
  for(const admit of [false,true])await sample("/permission auto",{auto:true,admit});
  console.log("Recorded "+checks.write()+" Web command lifecycle and permission write observations from "+count+" requests.");
};
