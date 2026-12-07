// Compare the observed active definition, pending/restored names, and entry
// into a harmless tool body after the stock session restored a branch.
module.exports=async function compare({compiler,pi,out,loop,env,fixture}) {
  const assert=require("node:assert/strict"), fs=require("node:fs"),path=require("node:path");
  const {file,load}=require("./source-fixture.cjs")(compiler,pi);
  const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {openRuntime}=require("./pi-session-source.cjs")(compiler,pi);
  const {SessionManager}=openRuntime({...fs,StringDecoder:require("node:string_decoder").StringDecoder,APP_NAME:"pi",
    getDefaultAgentDir:()=>root,createSessionId:()=>"fresh",randomUUID:require("node:crypto").randomUUID,
    normalizePath:path.normalize,resolvePath:path.resolve,pathsEqual:(a,b)=>a===b,join:path.join,dirname:path.dirname});
  const root=fs.mkdtempSync(path.join(out,"loadout-"));
  const agentSession=only(file("coding-agent/src/core/agent-session.ts"),n=>ts.isClassDeclaration(n)&&n.name?.text==="AgentSession");
  const Constructor=load("class Constructor {"+only(agentSession,ts.isConstructorDeclaration).getText()+"}","Constructor");
  const sdk=decl(file("coding-agent/src/core/sdk.ts"),"createAgentSession");
  const config=only(sdk,n=>ts.isNewExpression(n)&&n.expression.getText()==="AgentSession").arguments[0];
  const decision=config.properties.find(p=>p.name?.text==="usesDefaultTools").initializer.getText();
  const choose=load("function choose(options,toolModifiers){return "+decision+";}","choose");
  // Pre-built tool definitions and an inert agent replace model/provider setup.
  // Keep the constructor's actual build-then-restore order and restore method.
  for(const name of ["_installAgentToolHooks","_installAgentNextTurnRefresh","_installAgentRequestProjection",
    "_installAgentBoundaryHooks","_installHiddenDeclarationsProjection","_installAgentForcedPromptProjection"]) {
    Constructor.prototype[name]=()=>{};
  }
  const q=JSON.stringify, list=xs=>"["+xs.map(q).join(",")+"]", json=x=>"(j "+q(q(x))+")";
  const lines=["import PiRestoreTools","open HarnessSecurity PiInvocation PiRestoreTools Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null",

    "private def view (s : State) := [s.active.map Tool.name,s.pending,s.restored]",
    "private def ran (s : State) (key : String) := (enter .parallel s.active ⟨key,0,\"c\"⟩ "+
    "⟨false,false,true,false,false,false⟩ ⟨fun _ n=>some n,fun _ n=>some n⟩ true).map (fun e => e.tool.definition)"];
  const checks=term=>lines.push("#guard "+term);
  const delta=(role,add,remove)=>({role,toolsAdded:add.map(name=>({name,description:"transcript only"})),
    toolsRemoved:remove.map(name=>({name})),content:"ordinary payload",timestamp:0});
  const row=(id,parentId,message)=>({id,parentId,type:"message",message});
  const rows=[row("initial",null,delta("system",["read","write","later"],[])),
    row("assistant","initial",delta("assistant",["bash","addon"],["read"])),
    row("result","assistant",delta("toolResult",["bash"],["read"])),
    row("left","result",delta("system",["edit"],["write","addon"])),
    {id:"compact",parentId:"left",type:"compaction",summary:"fixture",message:delta("system",["bash"],["read"])},
    row("right","result",delta("system",["bash","write"],["read","write"])),
    row("plain",null,delta("user",["bash"],["read"])),row("empty",null,delta("system",[],[]))];
  const managers=new Map();
  try {
    for(const [i,leaf] of ["plain","empty","result","compact","right"].entries()) {
      const data=[{type:"session",version:3,id:"fixture",cwd:"/work"},...rows.filter(r=>r.id!==leaf),rows.find(r=>r.id===leaf)];
      const filename=path.join(root,leaf+".jsonl"), payload=data.map(q).join("\n")+(i%2?"":"\n");
      fs.writeFileSync(filename,payload);
      const manager=SessionManager.open(filename,root);
      assert.equal(manager.getBranch().at(-1).id,leaf);
      managers.set(leaf,manager);
      lines.push("private def file"+leaf+" := PiDiskRecovery.openRead true true .null (fun _ => \"unused\") "+
        "(PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine ["+
        q(payload.slice(0,87))+".toList,"+q(payload.slice(87))+".toList]))");
      checks("(file"+leaf+".map PiDiskRecovery.Opened.rows) == some ["+manager.fileEntries.map(json).join(",")+"]");
    }
    const base=["read","bash","edit","write"];
    let samples=0, calls=0, starts=0;
    for(const extension of [false,true])for(const excluded of [[],["write","later"]]) {
      const extra=extension?["addon","other","hidden"]:[];
      const names=base.concat(extra);
      const k="p"+Number(extension)+Number(excluded.length>0);
      const tools=names.map((name,i)=>"⟨"+q(name)+","+(i+1)+","+(i+1)+"⟩");
      lines.push("private def "+k+" : Policy := ⟨⟨"+list(excluded)+".contains,false,fun _ => true,false,fun _ => false,"+
        'fun n => if n="hidden" then "hidden" else "direct"⟩,['+tools.join(",")+"],"+list(base)+".contains,fun n => n != \"hidden\"⟩");
      for(const options of [{},{tools:["+bash","-read"]},{tools:["bash"]},{noTools:true}]) {
        const entries=options.tools?.some(x=>x.startsWith("+")||x.startsWith("-"))?options.tools:undefined;
        const initial=options.noTools?[]:options.tools && !entries?options.tools:["read","write"];
        const stubs=names.map((n,i)=>fixture(n,i+1,{exposure:n==="hidden"?"hidden":"direct"}));
        const {s}=env(stubs.slice(0,base.length),stubs.slice(base.length),{excluded});
        const manager=managers.get("compact");
        s.agent.subscribe=()=>()=>{};
        s.sessionManager=manager;
        s._setActiveTools(initial);
        const old=s.getActiveToolNames().map(n=>tools[names.indexOf(n)]);
        Object.setPrototypeOf(Constructor.prototype,Object.getPrototypeOf(s));
        Constructor.prototype._buildRuntime=function(){Object.assign(this,s);};
        const start=new Constructor({agent:s.agent,sessionManager:manager,usesDefaultTools:choose(options,entries),
          defaultToolModifiers:entries,initialActiveToolNames:initial});
        const views=[start.getActiveToolNames(),[...start._pendingToolNames],[...start._restoredToolNames]];
        const option=options.tools?"(some "+list(options.tools)+")":"none";
        checks("(view (startup "+k+" ["+old.join(",")+"] "+option+" "+!!options.noTools+" ["+
          manager.getBranch().map(json).join(",")+"])) == ["+views.map(list).join(",")+"]");
        starts++;
      }
      for(const leaf of ["plain","empty","result","compact","right"])for(const mods of [[],["+bash","-read","+later"],["-write","+write","-write","+","plain"]]) {
        const entered=[], stub=names.map((name,i)=>fixture(name,i+1,{exposure:name==="hidden"?"hidden":"direct"},entered));
        const {s}=env(stub.slice(0,base.length),stub.slice(base.length),{excluded});
        s._setActiveTools(["read","write"]);
        s.sessionManager=managers.get(leaf);
        s._pendingToolNames.add("old-pending");
        s._restoredToolNames.add("old-restored");
        const old=s.getActiveToolNames().map(n=>tools[names.indexOf(n)]);
        s._restoreToolsFromTranscript(mods);
        const id="s"+samples++;
        lines.push("private def "+id+" := file"+leaf+".bind (fun disk => fromOpened "+k+" ["+old.join(",")+"] "+list(mods)+" disk "+rows.length+")");
        const views=[s.getActiveToolNames(),[...s._pendingToolNames],[...s._restoredToolNames]];
        checks("("+id+".map view) == some ["+views.map(list).join(",")+"]");
        const toolList=s.agent.state.tools;
        for(const name of ["read","write","bash","addon"]) {
          const prior=entered.length;
          const call={type:"toolCall",id:"c",name,arguments:{count:7}};
          await loop.executeToolCalls({tools:toolList,messages:[]},{content:[call]},{toolExecution:"parallel"},
            new AbortController().signal,async()=>{});
          assert.ok(entered.length===prior || entered.length===prior+1);
          const token=entered.length===prior?undefined:entered[prior].token;
          checks("("+id+".bind (fun s => ran s "+q(name)+")) == "+(token===undefined?"none":"some "+token));
          calls++;
        }
      }
    }
    await require("./pi-restored-resource-compare.cjs")({compiler,pi,out,managers,root,loop,env,fixture});
    await require("./pi-tool-search-authority-compare.cjs")({compiler,pi,out,manager:managers.get("compact"),loop,env,fixture});
    await require("./pi-pending-tools-compare.cjs")({out,manager:managers.get("compact"),env,fixture,loop});
    fs.writeFileSync(path.join(out,"PiRestoreToolObservations.lean"),lines.join("\n")+"\n");
    console.log("Pi transcript loadout:",samples,"restores,",calls,"model call attempts,",starts,"constructor starts,",samples+calls+managers.size+starts,"observations");
  } finally {fs.rmSync(root,{recursive:true,force:true});}
};
