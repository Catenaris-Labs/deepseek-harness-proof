// Drive decoded Web requests through the gateway, settings controller, form mutation and
// a freshly created permission session. Profile IO and schema runtime objects are in memory.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createRequire} = require("node:module");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {Gateway,Policy,FixtureError} = require("./gateway-fixture.cjs")(compiler,dsh);
const {literal:L,oracle} = require("./oracle.cjs");
const checks = oracle(out,"DefaultPresetObservations","DefaultPreset",["open HarnessSecurity.DefaultPreset",
  "def phaseName : Phase → String | .write => \"write\" | .activate => \"activate\" | .restore => \"restore\" | .reactivate => \"reactivate\"",
  "def permissionRow (e : HarnessSecurity.Presets.Event) := match e with | .preset x => #[\"permission/preset\",x] | .sandbox x => #[\"sandbox/mode\",x] | .policy x => #[\"approval/policy\",x] | _ => #[]"]);
const get = (tree,names,env={}) => load(declarations(tree,names),"{"+names.join(",")+"}",env);
const lookup = createRequire(path.resolve(dsh,"packages/api/settings-controller/package.json"));
const zod = process.env.DSH_ZOD_ROOT || "zod";
assert.equal(lookup(path.join(zod,"package.json")).version,"4.6.6");
const controller = file("api/settings-controller/src/index.ts");
const Controller = methods(controller,["update","replace","mutate","write","provider"],{
  ...get(controller,["namespaceView","settingsNamespaceRequestSchema","rejected","settingsConflictOf","messageOf"],
    {z:lookup(zod).z,RemoteError:FixtureError}),Remote:()=>undefined,RemoteError:FixtureError
});
const settings = file("settings/settings/src/index.ts");
const schemaSource = file("settings/settings/src/schema.ts");
const form = {type:"object",meta:{},dict:{defaultPreset:{type:"string",meta:{}}}};
const schema = {type:"object",meta:{},dict:{defaultPreset:{type:"string",meta:{volatile:true}},presets:{type:"dict",meta:{}}}};
const classNode = (tree,name) => only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text===name);
form.toJSON=()=>({type:form.type,dict:form.dict});
schema.toJSON=()=>({type:schema.type,dict:schema.dict});
const Forms = methods(settings,["update","replace","mutate","write","describe","schema"],{
  FiberState:{ACTIVE:"active"},interpolate:(_ctx,value)=>value,
  ...get(settings,["inheritedConfig"],{resolveConfig:(_runtime,value)=>value}),
  ...get(schemaSource,["plainConfig"],{isVolatile:()=>false}),
  ...get(file("settings/settings/src/redact.ts"),["redactSecrets","walk","isRecord"]),
  SettingsConflictError:load(classNode(settings,"SettingsConflictError").getText(),"SettingsConflictError"),
  ...get(settings,["isPlainObject","applyPathOp","cloneJsonShaped","mergeLayers","member"]),
  ...get(schemaSource,["projectForm","isExpression","isVolatilePath"]),
  volatileForm:node=>{assert.equal(node,schema);return form;}
});
const presets=file("interaction/permission-presets/src/index.ts"), service=classNode(presets,"PermissionPresetService");
const ctor=only(service,ts.isConstructorDeclaration);
const pieces=[ctor,...["pinInitialPermission","derive","resolve","specOf","permissionState","defaultPreset"].map(name=>
  only(service,n=>(ts.isMethodDeclaration(n)||ts.isGetAccessorDeclaration(n))&&n.name.getText()===name))];
const Permission=load("class Permission extends Parent {"+pieces.map(n=>n.getText()).join("\n")+"}","Permission",{
  Parent:class{constructor(ctx){this.ctx=ctx;}},...get(presets,["EMPTY_KNOBS","CUSTOM_PRESET","AUTO_PRESET","AUTO_PRESET_SPEC"]),
  ...get(file("sandbox/sandbox-policy/src/session-mode.ts"),["setSandboxMode"]),
  ...get(file("interaction/user-approval/src/index.ts"),["setApprovalPolicy"],{APPROVAL_POLICIES:["ask","never"]})
});
const makeEditor=require("./default-preset-editor.cjs")(compiler,dsh);
const entries=JSON.parse(fs.readFileSync(path.join(out,"stock-presets.json"),"utf8"));
const {resolveSessionResource}=get(file("api/session-controller/src/session-resource.ts"),["resolveSessionResource"]);
const Ui = methods(file("client/ui-permission-presets/src/client/settings-store.ts"),["select"],{PERMISSION_SETTINGS_NS:"permission"});
const opt=v=>v===undefined?"none":"(some "+L(v)+")";
const inputTerm=(mode,values)=>mode==="mutate"?"(.mutate ["+values.map(opt).join(",")+"])":"(."+mode+" "+opt(values[0])+")";
const rawConfig=v=>v===undefined?{presets:entries}:{presets:entries,defaultPreset:v};
function experiment(initial) {
  let raw=rawConfig(initial), ackLost,history=[];
  const storage=makeEditor({presets:entries},raw,next=>{raw=next;});
  storage.entry.fiber.runtime={Config:schema};
  storage.entry.fiber.uid=1;
  storage.entry.fiber.ctx={fiber:{}};
  Object.defineProperty(storage.entry.fiber,"effectiveConfig",{get:()=>raw});
  storage.editor.configuration=()=>[{entry:storage.entry,inherited:{presets:entries},override:raw}];
  const forms=Object.assign(new Forms(),{revisions:new Map(),presentations:new Map(),
    ownerContext:{configEditor:storage.editor,emit(){}}});
  const describe=forms.describe.bind(forms);
  forms.describe=opts=>opts?.redactSecrets&&ackLost?[]:describe(opts);
  const revision=()=>forms.describe()[0].revision;
  const host=new Controller();
  host.ctx={get:()=>forms};
  const permission=new Permission({inject(){},shell:{sandboxMode:"workspace-write"},approval:{config:{policy:"ask"}}},
    {presets:entries,defaultPreset:{get:()=>raw.defaultPreset}});
  permission.permissionProjectionHandle={stateOf:()=>({preset:null,sandbox:null,approval:null,seeded:false})};
  async function issue(mode,values,role,expected,publish=true,loseAck=false) {
    const actual=revision(), prior=raw.defaultPreset;
    storage.refuse(publish?[]:["write"]);ackLost=loseAck;
    const name="settings/"+mode;
    const argument={mutate:"ops",replace:"section",update:"patch"}[mode];
    const descriptor={namespace:"settings",method:mode,implementation:mode,service:"fixture",invocation:{kind:"service"},
      parameters:["ns",argument,"expectedRevision"].map(wire=>({name:wire,wire}))};
    const input=mode==="mutate"?values.map(value=>value===undefined?{op:"unset",path:["defaultPreset"]}:
      {op:"set",path:["defaultPreset"],value}):values[0]===undefined?{}:{defaultPreset:values[0]};
    const gateway=new Gateway(), pol=new Policy(), ctx={get:()=>host};
    ctx.extend=()=>ctx;
    const kind=role==="session"?"session":"global", action=role==="otherMethod"?"sessions/list":name;
    const binding={resource:kind==="global"?{kind}:{kind,id:"child"},role:{actions:[action]}};
    const active=role!=="unregistered";
    pol.report=()=>{};
    pol.policies=new Map(active?[["member",{policy:{bindings:()=>[binding]}}]]:[]);
    gateway.resolveReceiverContext=async()=>ctx;
    gateway.resolveDescriptor=()=>descriptor;
    gateway.resourceReaders=()=>undefined;
    gateway.resolveParameter=async(p,args)=>args[p.wire];
    gateway.ctx={typert:{resources:{entries:()=>[{kind:"workspace",field:"workspaceId"},{kind:"session",resolve:resolveSessionResource}]}},remoteAccess:pol};
    const args={ns:"permission",[argument]:input,expectedRevision:expected};
    let err;
    try {
      await gateway.invoke({namespace:"settings",method:mode,args,peer:{principal:{kind:role==="owner"?"owner":"member"}},signal:new AbortController().signal});
    } catch(e){err=e;}
    const admitted=["owner","global"].includes(role);
    const expectedCode=!admitted?"remote-access/denied":expected!==undefined&&expected!==actual?"settings/conflict":
      !publish?"settings/rejected":loseAck?"gateway/internal":undefined;
    if(expectedCode===undefined && err) throw err;
    assert.equal(err?.code,expectedCode,err?.stack);
    const snap=active?'(fun _ _ => some [⟨'+L(kind)+','+L(kind==="global"?"":"id:child")+',#['+L(action)+'],false,false,"allow"⟩])':'(fun _ _ => none)';
    history.unshift("⟨"+[inputTerm(mode,values),opt(expected),actual,role==="owner",active,snap,publish].join(",")+"⟩");
    checks.observe("(fileArguments "+opt(prior)+" "+history[0]+" true "+publish+" true true true).map (fun v => v.toList.toArray) |>.toArray",
      storage.argumentsWritten().map(v=>v===undefined?[]:[v]));
    const label="after "+opt(initial)+" ["+history.join(",")+"]";
    checks.observe("("+label+").toList.toArray",raw.defaultPreset===undefined?[]:[raw.defaultPreset]);
    const rows=[];
    try {permission.pinInitialPermission({append:(tag,data)=>rows.push([tag,Object.values(data)[0]])});}
    catch(e){assert.match(e.message,/unknown default preset/);}
    checks.observe('((fresh ('+label+') "workspace-write").map permissionRow).toArray',rows);
  }
  async function race(first,second) {
    const expected=revision();
    const observed=[];
    const readForm=forms.describe;
    forms.describe=opts=>{const rows=readForm(opts); if(!opts)observed.push(rows[0].revision);return rows;};
    const results=await Promise.allSettled([first,second].map(value=>host.update("permission",{defaultPreset:value},expected)));
    // Order the observed outcomes in request order; both were enqueued before either acquired the lock.
    for(const result of results) if(result.status==="rejected") assert.equal(result.reason.code,"settings/conflict",result.reason.stack);
    const term=(value,actual)=>'⟨.update (some '+L(value)+'),some '+expected+','+actual+',true,false,(fun _ _ => none),true⟩';
    const firstActual=expected, secondActual=rawConfig(initial).defaultPreset===first?expected:expected+1;
    const trace="["+term(second,secondActual)+","+term(first,firstActual)+"]";
    checks.observe("("+trace+".reverse.map accepts).toArray",results.map(x=>x.status==="fulfilled"));
    checks.observe("(after "+opt(initial)+" "+trace+").toList.toArray",[raw.defaultPreset]);
    checks.observe('revisionAfter '+expected+' '+L(initial!==first),observed[1]);
  }
  function checkRevision(prior,changed) {
    revision();
    const known=forms.revisions.get(storage.entry.id);
    forms.revisions.set(storage.entry.id,{...known,revision:prior,raw:changed?"earlier snapshot":known.raw});
    checks.observe("(toString (revisionAfter "+String(prior)+" "+changed+"))",String(revision()));
  }
  return {issue,rev:revision,race,checkRevision};
}
async function main(){
  for(const role of ["owner","global","session","otherMethod","unregistered"]){
    for(const [mode,values] of [["update",["read-only"]],["update",[]],["replace",[]],["replace",["unlisted"]],
      ["mutate",[]],["mutate",["read-only",undefined]],["mutate",[undefined,"danger-full-access"]]]) {
      for(const rev of [0,1,undefined]) await experiment("workspace-write").issue(mode,values,role,rev);
    }
  }
  for(let mask=0;mask<16;mask++) {
    const phases=["write","activate","restore","reactivate"];
    const ok=phases.map((_,i)=>(mask&(1<<i))!==0);
    const base=rawConfig(undefined), candidate=rawConfig("read-only");
    const storage=makeEditor(base,rawConfig("workspace-write"),()=>{});
    storage.refuse(phases.filter((_,i)=>!ok[i]));
    let accepted=true;
    try{await storage.editor.edit(storage.entry,()=>candidate);}
    catch(e){assert.match(e.message,/^fixture (write|activate|restore|reactivate)$/);accepted=false;}
    const result="(editor "+ok.join(" ")+")";
    const edit='⟨.replace (some "read-only"),none,0,true,false,(fun _ _ => none),false⟩';
    checks.observe('(fileArguments (some "workspace-write") '+edit+' true '+ok.join(" ")+').map (fun v => v.toList.toArray) |>.toArray',
      storage.argumentsWritten().map(v=>v===undefined?[]:[v]));
    checks.observe(result+".accepted",accepted);
    checks.observe("("+result+".calls.map phaseName).toArray",storage.attempts());
  }
  for(const count of [0,1,2**53-2,2**53-1,2**53]) for(const differs of [false,true])
    experiment(undefined).checkRevision(count,differs);
  await experiment("workspace-write").race("read-only","danger-full-access");
  await experiment("workspace-write").race("danger-full-access","read-only");
  await experiment("workspace-write").race("workspace-write","read-only");
  const e=experiment(undefined);
  await e.issue("mutate",["read-only"],"global",0);
  await e.issue("replace",["danger-full-access"],"owner",0);
  await e.issue("update",["workspace-write"],"owner",e.rev(),false);
  await e.issue("update",["workspace-write"],"global",e.rev(),true,true);
  await e.issue("mutate",[undefined],"owner",e.rev());
  const page=new Ui(), requests=[];
  page.store={getSnapshot:()=>({writable:true}),update(){}};
  page.describeFace={getSnapshot:()=>({view:{namespaces:[{ns:"permission",revision:e.rev()}]}}),acceptView(){}};
  page.ctx={remote:{settings:{mutate:async(ns,ops,rev)=>{
    requests.push([ns,ops[0].path[0],ops[0].value,String(rev)]);
    await e.issue("mutate",ops.map(o=>o.value),"owner",rev);
    return {ok:true,value:{}};
  }}}};
  const rev=e.rev();
  await page.select("read-only");
  checks.observe('#[defaultSection,defaultField,"read-only",'+L(String(rev))+']',requests[0]);
  console.log("Default permission settings observations:",checks.write());
}
main().catch(e=>{console.error(e);process.exitCode=1;});
