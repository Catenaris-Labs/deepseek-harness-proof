// Compare ordinary pre-request and post-response compaction admission. The
// completion/compaction body is replaced by a recorder; no provider is called.
const assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {file,core,exportsOf,api,methods,comp,transcript,convertToLlm} = require("./pi-compaction-source.cjs")(compiler,pi);
const {literal,oracle} = require("./oracle.cjs");
const overflow=exportsOf(file("ai/src/utils/overflow.ts"),["OVERFLOW_PATTERNS","NON_OVERFLOW_PATTERNS",
  "CEREBRAS_BODYLESS_OVERFLOW_PATTERN","isContextOverflow","isRecoverableLength"]);
const virtual=exportsOf(core("virtual-models"),["VIRTUAL_MODEL_API","VIRTUAL_MODEL_STATE_ENTRY","isVirtualModel","getVirtualModelState"]);
const {getLatestCompactionEntry}=exportsOf(core("session-manager"),["getLatestCompactionEntry"]);
const Agent=methods(core("agent-session"),["_exceedsCompactionThreshold","_compactBeforeNextAssistantResponse",
  "_installAgentRequestProjection","_checkCompaction","_modelForMessage","_findPersistedMessageEntryId"],{...comp,...overflow,...virtual,convertToLlm,getLatestCompactionEntry});
const time=Date.parse("2025-03-01T00:00:00.000Z");
const stamp=new Date(time).toISOString(), text=text=>({type:"text",text});
const use=(input,output=0,totalTokens=0)=>({input,output,cacheRead:1,cacheWrite:2,totalTokens});
const assistant=(stopReason,usage,other={})=>({role:"assistant",timestamp:time+1,provider:"p",model:"m",
  stopReason,usage,content:[text("reply")],...other});
const user=content=>({role:"user",content,timestamp:1});
const sys=(content,other)=>({role:"system",content,timestamp:3,...other});
const message=message=>({type:"message",message});
const batch=xs=>xs.map((row,i)=>({...row,id:"r"+i,parentId:i?"r"+(i-1):null,timestamp:stamp}));
const edit=(i,replacement)=>({type:"context_edit",targetId:"r"+i,replacement});
const cp={type:"compaction",summary:"checkpoint",firstKeptEntryId:"r0",tokensBefore:9,systemMessage:sys("checkpoint",{})};
const hidden=(cmd,output)=>message({role:"bashExecution",command:cmd,output,timestamp:99,excludeFromContext:true});
const h=hidden("private",""),j=hidden("other","🌿".repeat(70));
const a=message(assistant("stop",use(7,1,13)));
const ordinary=message(user("hello"));
const systems=[message(sys("alpha",{sections:{x:"one",y:"two"},toolsAdded:[{name:"t",description:"first"}]})),
  message(sys([text("β"),text("🌿")],{sections:{x:null,z:"n"},toolsRemoved:[{name:"t"}],toolsAdded:[{name:"z"}]}))];
const errored=message(assistant("error",use(0),{errorMessage:"context length exceeded"}));
const histories=[[],[h],[j],systems,[...systems,a,h,ordinary],[...systems,a,j,ordinary],
  [ordinary,a,edit(0,{content:"new"}),h],[ordinary,edit(0,null),a,j],
  [ordinary,a,cp,h],[ordinary,a,cp,edit(1,null),j,a],
  [ordinary,a,errored,h],[ordinary,a,edit(1,null),j],[ordinary,h,a,edit(1,{content:"edit"}),ordinary],
  [ordinary,message(assistant("aborted",use(33))),message(assistant("stop",use(0,0,0)))],
  [ordinary,message(assistant("stop",use(7,3))),message(assistant("error",use(13))),j]];
const defs=["open PiCompactionTrigger PiContextProjection Lean Fork",
  "private def json (s : String) := (Json.parse s).toOption.getD .null",
  "private def millis (_ : String) : Json := toJson "+time,
  "private def cost (v : Json) := PiContextSecrecy.units v.compress",
  "private def summary (s : Usage) := toJson [toJson s.total,toJson s.provider,toJson s.trailing,toJson s.index]"];
const checks=oracle(out,"PiTriggerObservations","PiCompactionTrigger",defs);
const json=v=>"(json "+literal(JSON.stringify(v))+")";
const natInt=n=>n<0?"("+n+")":String(n);
const encode=xs=>"["+xs.map(json).join(",")+"]";
const checkJson=(term,v)=>checks.observe("("+term+" == "+json(v)+")",true);
const view=s=>[s.tokens,s.usageTokens,s.trailingTokens,s.lastUsageIndex];
const modes=new Set();
let postCount=0;
async function trial(rows,p,live,m,config,idKind,expectedName){
  const {enabled,window,reserve,same,attempted,skipAborted}=config;
  const model={provider:"p",id:"m",api:"test",contextWindow:window,maxTokens:16};
  const sm={getBranch:()=>rows,buildSessionProjection:()=>p};
  const agent=Object.assign(new Agent(),{model,sessionManager:sm,settingsManager:{getCompactionSettings:()=>({enabled,reserveTokens:reserve})},
    agent:{state:{messages:live}},_entryIdsByMessage:new Map(),_overflowRecoveryAttempted:attempted});
  if(!same)m={...m,model:"different"};
  if(idKind!==undefined)agent._entryIdsByMessage.set(m,idKind);
  const chosen=agent._findPersistedMessageEntryId(m);
  const calls=[];
  agent._runAutoCompaction=async(reason,retry)=>{calls.push([reason,retry]);return true;};
  agent._omitRecoveryAttempt=msg=>{assert.equal(msg,m);calls.push(["omit"]);};
  agent._emit=e=>{calls.push(["report",e.errorMessage]);};
  agent._emitSessionCompactFailed=async e=>{assert.equal(e.errorMessage,calls[0][1]);};
  const yes=await agent._checkCompaction(m,skipAborted);
  let mode="skip";
  if(calls[0]?.[0]==="report") mode=calls[0][1].startsWith("Context overflow")?"reportOverflow":"reportLength";
  else if(calls[0]?.[0]==="omit"){
    assert.deepEqual(calls,[["omit"],["overflow",true]]);
    assert.equal(agent._failedResponse,m);assert.equal(agent._overflowRecoveryAttempted,true);
    mode="omitAndRetry";
  }else if(calls.length){assert.equal(calls[0][1],false);mode=calls[0][0];}
  assert.equal(yes,["threshold","overflow","omitAndRetry"].includes(mode));
  modes.add(mode);
  const id=chosen===undefined?"none":"(some "+literal(chosen)+")";
  const direct=m.usage?comp.calculateContextTokens(m.usage):0;
  const args=[id,literal(m.stopReason),m.timestamp,direct,same,overflow.isContextOverflow(m),
    overflow.isContextOverflow(m,window),overflow.isRecoverableLength(m,model.maxTokens),attempted,skipAborted,enabled,natInt(window),natInt(reserve)];
  const n="post"+postCount++;
  defs.push("private def "+n+" : Check := ⟨"+args.join(",")+"⟩");
  const cached=idKind===undefined?"none":"(some "+literal(idKind)+")";
  const hits=rows.map((e,i)=>e.message===m?i:-1).filter(i=>i>=0);
  const liveIndex=live.indexOf(m);
  const ref=n+"Ref";
  defs.push("private def "+ref+" : Identity := ⟨"+cached+",fun i => (["+hits.join(",")+"] : List Nat).contains i,"+
    (liveIndex<0?"none":"some "+liveIndex)+"⟩");
  checkJson("toJson (persistedId millis "+expectedName+" "+ref+")",chosen??null);
  checks.observe("(afterLocated millis cost "+expectedName+" "+encode(live)+" "+ref+" "+n+" == Action."+mode+")",true);
}
async function main(){
  for(const [i,raw] of histories.entries()){
    const rows=batch(raw),name="path"+i,p=api.buildSessionProjection(rows);
    const estimate=comp.estimateProjectedContextTokens(p,rows);
    defs.push("private def "+name+" : List Json := "+encode(rows));
    defs.push("private def p"+i+" := projectPath millis "+name);
    checkJson("summary (onPath millis cost "+name+")",view(estimate));
    checkJson("toJson (currentSystem ((p"+i+".entries.flatMap Prod.snd).filter (fun m => PiContextSecrecy.role m == \"system\")))",
      transcript.getCurrentSystemMessage(p.messages)??null);
    checkJson("summary (fromMessages ((p"+i+".entries.flatMap Prod.snd).map (sample cost \"\")))",
      view(comp.estimateContextTokens(p.messages)));
    for(const [window,reserve,enabled] of [[0,20,true],[estimate.tokens+5,5,true],[estimate.tokens+4,5,true],[4,9,false]]){
      const sm={getBranch:()=>rows,buildSessionProjection:()=>p},model={contextWindow:window,api:"test"};
      const agent=Object.assign(new Agent(),{sessionManager:sm,model,settingsManager:{getCompactionSettings:()=>({enabled,reserveTokens:reserve})}});
      let count=0;
      agent._runAutoCompaction=async(reason,retry)=>{assert.equal(reason,"threshold");assert.equal(retry,false);count++;};
      const value=agent._exceedsCompactionThreshold(model,p);
      const returned=await agent._compactBeforeNextAssistantResponse({});
      assert.deepEqual(returned.messages,p.messages);assert.equal(count,Number(value));
      checks.observe("exceeds (onPath millis cost "+name+").total "+window+" "+reserve+" "+enabled,value);
      // Virtual selections defer the same test until the physical model is known.
      agent.model={provider:"router",id:"v",api:virtual.VIRTUAL_MODEL_API};
      agent.agent={state:{model:agent.model,tools:[],thinkingLevel:"off"}};
      agent._modelRuntime={resolveModel:async()=>({model,thinkingLevel:"off"})};
      const pre=count;
      await agent._compactBeforeNextAssistantResponse({});
      assert.equal(count,pre);
      agent._installAgentRequestProjection();
      const routed=await agent.agent.prepareRequest({context:{}});
      assert.equal(routed.model,model);
      checks.observe("exceeds (onPath millis cost "+name+").total "+window+" "+reserve+" "+enabled,count===pre+1);
    }
    const directM=rows.find(e=>e.message?.role==="assistant")?.message??assistant("stop",use(4));
    const zero={input:0,output:0,cacheRead:0,cacheWrite:0,totalTokens:0};
    const profile={enabled:true,window:12,reserve:2,same:true,attempted:false,skipAborted:true};
    for(const [m,patch,id] of [
      [directM,{},undefined],[directM,{same:false},undefined],[directM,{enabled:false},undefined],
      [assistant("error",zero,{errorMessage:"context length exceeded"}),{},"r1"],
      [assistant("error",zero,{errorMessage:"context length exceeded"}),{attempted:true},undefined],
      [assistant("length",use(2,1)),{attempted:true},undefined],
      [assistant("stop",use(24)),{},undefined],
      [assistant("aborted",zero),{},undefined],[assistant("aborted",zero),{skipAborted:false},undefined],
      [assistant("error",zero,{errorMessage:"busy"}),{window:0},undefined],
      [assistant("stop",use(20),{timestamp:time}),{},undefined]
    ])await trial(rows,p,p.messages,m,{...profile,...patch},id,name);
    const assistantPosition=p.messages.findIndex(m=>m.role==="assistant");
    if(assistantPosition>=0){
      // A reconstructed live object can have no matching reference in the branch.
      const live=p.messages.slice();
      const reconstructed={...live[assistantPosition]};
      live[assistantPosition]=reconstructed;
      await trial(rows,p,live,reconstructed,profile,undefined,name);
      await trial(rows,p,live,reconstructed,profile,"cached-id",name);
    }
    if(rows.some(e=>e.type==="compaction")){
      const stale=assistant("stop",use(50),{timestamp:time-1});
      await trial(rows,p,[stale,user("later")],assistant("error",zero),profile,undefined,name);
    }
  }
  function fixedThreshold(row){
    const rows=batch([ordinary,row]),projection=api.buildSessionProjection(rows);
    const estimate=comp.estimateProjectedContextTokens(projection,rows);
    return comp.shouldCompact(estimate.tokens,20,{enabled:true,reserveTokens:0});
  }
  assert.equal(fixedThreshold(h),false);
  assert.equal(fixedThreshold(j),false);
  assert.equal(fixedThreshold(message({...j.message,excludeFromContext:false})),true);
  assert.deepEqual([...modes].sort(),["omitAndRetry","overflow","reportLength","reportOverflow","skip","threshold"]);
  console.log(checks.write()+" Pi compaction checks from "+histories.length+" paths, including "+postCount+" post-response decisions and all six actions.");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
