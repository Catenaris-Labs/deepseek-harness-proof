// Compare the permission log as actually emitted by the stock service, including
// partial writes. All sessions, policy registrations and append calls are in memory.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {literal,oracle} = require("./oracle.cjs");
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {Gateway,Policy,FixtureError} = require("./gateway-fixture.cjs")(compiler,dsh);
const observe = oracle(out,"PresetObservations","Presets");
const tree = file("interaction/permission-presets/src/index.ts");
const read = (source,names,env) => load(declarations(source,names),"({"+names.join(",")+"})",env);
const {applyPermissionEvent,AUTO_PRESET,AUTO_PRESET_SPEC,CUSTOM_PRESET} = read(tree,
  ["applyPermissionEvent","AUTO_PRESET","AUTO_PRESET_SPEC","CUSTOM_PRESET"]);
const {setSandboxMode} = read(file("sandbox/sandbox-policy/src/session-mode.ts"),["setSandboxMode"]);
const {setApprovalPolicy} = read(file("interaction/user-approval/src/index.ts"),["setApprovalPolicy"],
  {APPROVAL_POLICIES:["ask","never"]});
const {resolveSessionResource} = read(file("api/session-controller/src/session-resource.ts"),["resolveSessionResource"]);
const Preset = methods(tree,["setPreset","switchPreset","callSession","apply","pinInitialPermission","derive",
  "current","resolve","specOf","permissionState"],{
  AUTO_PRESET,AUTO_PRESET_SPEC,CUSTOM_PRESET,setApprovalPolicy,setSandboxMode,Remote:()=>()=>{},RemoteError:FixtureError
});
const entries = JSON.parse(require("node:fs").readFileSync(require("node:path").join(out,"stock-presets.json"),"utf8"));
const defaults=entries["workspace-write"];
const lean = "HarnessSecurity.Presets.";
const option = v=>v===null ? "none" : "(some "+literal(v)+")";
const bundle = b=>"⟨"+literal(b.sandbox)+","+literal(b.approval)+"⟩";
const catalog = "["+Object.entries(entries).map(([k,b])=>"("+literal(k)+","+bundle(b)+")").join(",")+"]";
const initial = {preset:null,sandbox:null,approval:null,seeded:false};
const tagged = e=>[e.type,e.data.preset ?? e.data.mode ?? e.data.policy ?? ""];
const termState = s=>"⟨"+[option(s.preset),option(s.sandbox),option(s.approval),s.seeded].join(",")+"⟩";
const eventWire = "fun (e : HarnessSecurity.Presets.Event) => match e with | .preset n => #[\"permission/preset\",n] | .sandbox m => #[\"sandbox/mode\",m] "+
  "| .policy p => #[\"approval/policy\",p] | .endSeed => #[\"session/end-seed\",\"\"] | .unrelated => #[\"other\",\"\"]";
function fixture(start,auto,admit,limit,live=true,subject) {
  const service=new Preset(), rows=[];
  let state=start;
  const session=subject ?? {id:"target"};
  const original=session.append;
  session.append=function(type,data) {
    if(rows.length===limit) throw Error("fixture append refused");
    const result=original?.call(this,type,data);
    rows.push({session:this.id,type,data});
    state=applyPermissionEvent(state,{type,data});
    return result;
  };
  service.presets=entries;
  service.autoAdmit=auto ? ()=>{if(!admit) throw Error("fixture auto gate");} : undefined;
  service.permissionProjectionHandle={stateOf:()=>state};
  service.defaultPreset="workspace-write";
  service.ctx={shell:{sandboxMode:defaults.sandbox},approval:{config:{policy:defaults.approval}},
    sessions:{get:sid=>sid===session.id && live ? session : undefined}};
  Object.defineProperty(service,"names",{configurable:true,get:()=>Object.keys(entries)});
  return {service,rows,session,state:()=>state,release:()=>{if (subject) session.append=original;}};
}
function checkPin(start,auto,admit) {
  const f=fixture(start,auto,admit,Infinity);
  let failed=false;
  try { f.service.pinInitialPermission(f.session); } catch(e) {failed=true;}
  assert.equal(failed,start.preset === "auto" && (!auto || !admit));
  const term=lean+"pin "+catalog+" "+auto+" "+admit+" "+bundle(defaults)+' "workspace-write" '+termState(start);
  observe.observe("("+term+" |>.map ("+eventWire+")).toArray",f.rows.map(tagged));
}
async function checkSet({target,rule="allow",owner=false,live=true,auto=true,admit=true,limit=3,start=initial,subject}) {
  const f=fixture(start,auto,admit,limit,live,subject);
  const sid=f.session.id;
  const action="permissionPresets/set";
  const gw=new Gateway(),pol=new Policy(),principal={kind:owner?"owner":"member"};
  const resourceId=rule==="otherSession"?"elsewhere":sid;
  const registered=rule!=="noPolicy";
  const decisions={kind:"session",id:resourceId};
  const condition=rule==="readOnly" ? ({args})=>({kind:args.request.preset==="read-only" ? "allow":"deny",reason:"fixture"}) : undefined;
  pol.policies=new Map(registered?[["member",{policy:{bindings:()=>[{resource:decisions,
    role:{actions:[action]},condition}]}}]]:[]);
  pol.report=()=>{};
  const descriptor={namespace:"permissionPresets",method:"set",implementation:"setPreset",service:"fixture",
    parameters:[{name:"request",wire:"request"}],invocation:{kind:"service"}};
  const ctx={get:()=>f.service,extend:()=>ctx};
  gw.resolveReceiverContext=async()=>ctx;
  gw.resolveDescriptor=(ns,m)=>{assert.equal(ns+"/"+m,action);return descriptor;};
  gw.resourceReaders=()=>undefined;
  gw.resolveParameter=async(p,args)=>args[p.wire];
  gw.ctx={typert:{resources:{entries:()=>[{kind:"workspace",field:"workspaceId"},{kind:"session",resolve:resolveSessionResource}]}},
    remoteAccess:pol};
  const req={sessionId:sid,preset:target};
  const success=await gw.invoke({namespace:descriptor.namespace,method:"set",args:{request:req},
    peer:{principal},signal:new AbortController().signal}).then(value=>({value}),e=>({error:e})).finally(f.release);
  if(success.error) assert.ok(["gateway/bad-request","remote-access/denied"].includes(success.error.code),String(success.error));
  const metadata=termState(start);
  const decision=rule==="readOnly" ? '(if req.target = "read-only" then "allow" else "deny")' : '"allow"';
  const policy=registered ? '(fun req _ _ => some [⟨"session",'+literal("id:"+resourceId)+',#["permissionPresets/set"],'+
    !!condition+',false,'+decision+"⟩])" : "(fun _ _ _ => none)";
  const read='(fun sid => if sid = '+literal(sid)+' ∧ '+live+' = true then some ⟨'+metadata+','+metadata+'⟩ else none)';
  const request='⟨'+literal(sid)+','+literal(target)+'⟩';
  const written=lean+'switchLog '+request+' '+[owner,registered,auto,admit].join(" ")+
    ' [("workspace",some [])] [] '+policy+' '+read+' '+catalog+' '+bundle(defaults)+' '+limit;
  observe.observe("("+written+" |>.map (fun (sid,e) => #[sid] ++ ("+eventWire+") e)).toArray",
    f.rows.map(e=>[e.session,...tagged(e)]));
  if(success.value) {
    const state=termState(f.state());
    observe.observe(lean+"derive "+catalog+" "+auto+" "+bundle(defaults)+" "+state,success.value.currentValue);
  }
  const call = "(⟨" + [request,owner,registered,auto,admit,'[("workspace",some [])]',"[]",
    policy,read,catalog,bundle(defaults),limit].join(",") + "⟩ : PresetHistory.Call)";
  return {call,state:f.state()};
}
(async()=>{
  for(const saved of [null,"auto","read-only"]) for(const sandbox of [null,"workspace-write","danger-full-access"])
    for(const approval of [null,"ask","never"]) for(const seeded of [false,true])
      for(const [auto,admit] of [[true,true],[true,false],[false,false]]) checkPin({preset:saved,sandbox,approval,seeded},auto,admit);
  for(const target of [...Object.keys(entries),"auto","unknown"])
    for(const rule of ["allow","otherSession","noPolicy","readOnly"])
      for(const owner of [false,true]) await checkSet({target,rule,owner});
  for(const target of ["auto","danger-full-access"]) for(const limit of [0,1,2,3])
    for(const opts of [{},{auto:false},{admit:false},{live:false},
      {start:{preset:"auto",sandbox:"danger-full-access",approval:"never",seeded:true}}]) await checkSet({target,limit,...opts});
  await require("./preset-history-compare.cjs")({compiler,dsh,out,checkSet,initial});
  await require("./permission-command-compare.cjs")({compiler,dsh,out,fixture,catalog,defaults,bundle,termState,eventWire,initial});
  console.log("Recorded "+observe.write()+" preset-switch and restore observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
