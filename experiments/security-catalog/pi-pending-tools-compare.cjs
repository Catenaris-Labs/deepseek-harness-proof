// Follow a missing transcript name until a later registration. The fixture
// supplies harmless bodies, while the source session and scheduler select them.
module.exports=async function compare({out,manager,env,fixture,loop}) {
  const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
  const q=JSON.stringify, list=xs=>"["+xs.map(q).join(",")+"]";
  const rows=manager.fileEntries.map(r=>"(j "+q(q(r))+")").join(",");
  const lines=["import PiPendingTools","open HarnessSecurity PiInvocation PiRestoreTools PiPendingTools Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null","private def branch := ["+rows+"]",
    'private def base : List Tool := [⟨"read",1,1⟩,⟨"edit",2,2⟩]',
    "private def cat (ext : List Tool) (enabled : Bool) (exposure : String) (excluded : Bool) (matched : Option (List String)) : Catalog :=",
    '  ⟨⟨fun k => excluded && k=="later",matched.isSome,fun k => (matched.getD []).contains k,false,fun _ => false,',
    '    fun k => if k="later" then exposure else "direct"⟩,base,ext,fun k => if k="later" then enabled else true⟩',
    "private def beginAt (c : Catalog) : Live := ⟨c,(fromOpened c.policy [] [] ⟨branch,true,false⟩ branch.length).getD ⟨[],[],[]⟩⟩",
    'private def view (x : Live) := [names x.state,x.state.pending,x.state.restored]',
    'private def body (x : Live) := (enter .parallel x.state.active ⟨"later",0,"c"⟩ '+
    '⟨false,false,true,false,false,false⟩ ⟨fun _ n => some n,fun _ n => some n⟩ true).map (fun e => e.tool.definition)'];
  let cases=0,stages=0,calls=0,starts=0;
  const scenarios=[
    {before:"keep",hit:true},{before:"removeRestored",hit:false},{before:"removeFresh",hit:true},
    {before:"add",hit:true},{before:"run",hit:false},{before:"prepareFail",hit:true},
    {before:"prepareChangeFail",hit:true},{before:"recordFail",hit:true},{before:"promptFail",hit:false},
    {before:"run",automatic:true,hit:true},{before:"run",explicit:["later"],hit:true},
    {before:"run",explicit:[],automatic:true,hit:false},{before:"run",include:true,automatic:true,hit:true},
    {before:"run",matched:["read","edit","fresh","later"],hit:true},
    {before:"keep",excluded:true,hit:false},{before:"keep",exposure:"hidden",hit:false},
    {before:"keep",exposure:"deferred",hit:true}
  ];
  for(const options of scenarios) {
    const {before,automatic=false,exposure="direct",excluded=false,matched,include=false,explicit,hit}=options;
    const entered=[];
    const item=(name,token,enabled=true,level="direct")=>Object.assign(fixture(name,token,{exposure:level},entered),{defaultActive:enabled});
    const extra=[item("fresh",3)];
    const {s}=env([item("read",1),item("edit",2)],extra,{excluded:excluded?["later"]:[],matched});
    s.sessionManager=manager;
    s._restoreToolsFromTranscript();
    const cat=(id,level)=>"(cat [⟨\"fresh\",3,3⟩"+(id?',⟨"later",'+id+","+id+"⟩":"")+"] "+automatic+
      " "+q(level)+" "+excluded+" "+(matched?"(some "+list(matched)+")":"none")+")";
    let state="x"+cases+"_0";
    lines.push("private def "+state+" := beginAt "+cat(0,exposure));
    const inspect=()=>{
      lines.push("#guard view "+state+" == ["+[s.getActiveToolNames(),[...s._pendingToolNames],[...s._restoredToolNames]].map(list).join(",")+"]");
      stages++;
    };
    function advance(action) {
      const next=state+"a";
      lines.push("private def "+next+" := step "+state+" ("+action+")");
      state=next;
    }
    lines.push("#guard (fromOpened "+cat(0,exposure)+".policy [] [] ⟨branch,true,false⟩ branch.length).isSome");
    inspect();
    if(["removeRestored","removeFresh","add"].includes(before)) {
      const requested=before==="removeRestored"?["edit","fresh"]:before==="removeFresh"?["read","edit"]:["read","edit","fresh","unknown"];
      s.setActiveToolsByName(requested);
      advance(".set "+list(requested));
      inspect();
    } else if(before!=="keep") {
      const prior=[...s._pendingToolNames];
      let reached=false;
      Object.assign(s,{_prepareRun:async()=>{
          if(before==="prepareChangeFail") {s._applyToolLoadout(["edit"]);advance('.prepare ["edit"]');throw Error(before);}
          if(before==="prepareFail")throw Error(before);
          return [];
        },_resolveIdleWaitIfIdle(){},
        _flushPendingBashMessages(){},_flushPendingCustomMessages(){},
        _recordSelection(){assert.deepEqual([...s._pendingToolNames],prior);if(before==="recordFail")throw Error(before);},
        _handlePostAgentRun:async()=>false,_runBeforeSettleBoundary:async()=>false,_emitAgentSettled:async()=>{}});
      s.agent.prompt=async()=>{reached=true;assert.equal(s._pendingToolNames.size,0);if(before==="promptFail")throw Error(before);};
      const job=s._startRun({},()=>assert.deepEqual([...s._pendingToolNames],prior));
      if(before==="run")await job;else await assert.rejects(job,e=>e.message===before);
      assert.equal(reached,before==="run"||before==="promptFail");
      if(reached)advance(".start");
      inspect();starts++;
    }
    // Second registration replaces the definition behind the same name.
    for(const id of [4,5]) {
      const tool=item("later",id,automatic,exposure);
      if(id===4)extra.push(tool);else extra[1]=tool;
      const opt=explicit!==undefined || include?{activeToolNames:explicit,includeAllExtensionTools:include}:undefined;
      s._refreshToolRegistry(opt);
      advance(".refresh "+cat(id,exposure)+" ⟨"+(explicit?"some "+list(explicit):"none")+","+include+"⟩");
      inspect();
      const n=entered.length, args={count:7}, tools=s.agent.state.tools;
      await loop.executeToolCalls({tools,messages:[]},{content:[{type:"toolCall",id:"c",name:"later",arguments:args}]},
        {toolExecution:"parallel"},new AbortController().signal,async()=>{});
      assert.equal(entered.length,n+Number(hit));
      if(hit)assert.equal(entered[n].token,id);
      lines.push("#guard body "+state+" == "+(hit?"some "+entered[n].token:"none"));
      calls++;
    }
    cases++;
  }
  fs.writeFileSync(path.join(out,"PiPendingToolObservations.lean"),lines.join("\n")+"\n");
  console.log("Pi delayed tool registration:",cases,"histories,",stages,"state comparisons,",calls,"call attempts,",starts,"run-start attempts");
};
