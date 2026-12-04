const assert=require("node:assert/strict"),path=require("node:path");
const {createRequire}=require("node:module");
module.exports=function fixtures(compiler,dsh){
  const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,dsh);
  const tree=file("session/session-projection/src/index.ts"),pol=file("sandbox/sandbox-policy/src/index.ts");
  const approval=file("interaction/user-approval/src/index.ts"),core=file("core/session/src/index.ts");
  const requireDSH=createRequire(path.resolve(dsh,"packages/session/session-projection/package.json"));
  const zod=requireDSH(process.env.DSH_ZOD_ROOT||"zod").z;
  const unit=only(pol,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.sessionProjections.register").arguments[0];
  const modeDef=load(declarations(pol,["sandboxModeStateSchema"]),"("+unit.getText()+")",{zod});
  const approvalDef=load(declarations(approval,["approvalStateDefinition"]),"approvalStateDefinition",{zod});
  const src=only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text==="SessionProjectionRegistry");
  const operations=["register","acquire","buildCell","cellFor","advanceCell","drive","restore","hydrate","checkpoint"];
  const classBody=src.members.filter(m=>ts.isMethodDeclaration(m)&&m.body&&operations.includes(m.name.getText()));
  const cursorBefore=load(declarations(tree,["cursorBefore"]),"cursorBefore",{SessionSeq:x=>x});
  const Registry=load("class Registry{"+classBody.map(m=>m.getText()).join("\n")+"}","Registry",
    {cursorBefore,SessionSeq:x=>x,SessionLogOffset:x=>x});
  const cls=only(core,n=>ts.isClassDeclaration(n)&&n.name?.text==="Session");
  const access=cls.members.filter(m=>m.name&&["seq","eventAt","snapshotEvents"].includes(m.name.getText()));
  assert.equal(access.length,3);
  const Session=load("class Session{"+access.map(m=>m.getText()).join("\n")+"}","Session",{SessionLogOffset:x=>x});
  const Policy=methods(pol,["resolve","overrideOf","sessionWorkspaceRoot"],{isExecutionWorldPath:path.isAbsolute});
  const writer=file("sandbox/sandbox-policy/src/session-mode.ts");
  const setSandboxMode=load(declarations(writer,["setSandboxMode"]),"setSandboxMode");
  async function registry(modeOnly=false){
    const reg=Object.assign(new Registry(),{registrations:new Map(),listeners:new Set(),eventListeners:new Set(),
      ctx:{effect:fn=>fn(),fiber:{assertActive(){}}}});
    const mode=await reg.register(modeDef),approval=modeOnly?undefined:await reg.register(approvalDef);
    return {reg,mode,approval};
  }
  function session(id,events=[]){
    const s=Object.assign(new Session(),{id,header:{cwd:"/fixture"},inheritedEventCount:0,log:[]});
    s.append=(type,data)=>append(s,{type,data});
    for(const e of events)append(s,e);
    return s;
  }
  function append(s,event){
    s.eventsSnapshot=undefined;
    const row={...event,seq:s.log.length};s.log.push(row);return row;
  }
  return {registry,session,append,Policy,setSandboxMode,modeDef,approvalDef};
};
