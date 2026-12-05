// Compare the registered tool, manager lock/retry loop and the recipient's
// relay message. No tasks are launched; steer records actual inputs.
const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {context,agent,catTerm,apply,SubagentError,ToolContextUnavailableError}=require("./interrupt-compare.cjs");
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal:L}=require("./oracle.cjs");
const sub=n=>file("subagent/subagent/src/"+n+".ts");
const get=(tree,ns,env={})=>load(declarations(tree,ns),"({"+ns.join(",")+"})",env);
const {deepFreeze}=get(file("util/values/src/index.ts"),["deepFreeze"]);
const {contentHasImage}=get(file("llm/llm/src/content.ts"),["contentHasImage"]);
const {ChildLock,activationAgent,requireLocalActivation}=get(sub("activation"),["ChildLock","activationAgent","requireLocalActivation"],{SubagentError});
const {agentAddress}=get(sub("names"),["ROOT_AGENT_NAME","agentAddress"]);
const src=sub("manager");
const Core=methods(file("core/agent-loop/src/agent.ts"),["steer","send"]);
const {Session}=require("./session-format-fixture.cjs")(compiler,root);
const Inbox=methods(file("core/agent-loop/src/inbox.ts"),["splice","mutate"]);
const listen=(event)=>only(decl(src,"materializeTracked"),n=>ts.isCallExpression(n)&&
  n.expression.getText()==="activation.handle.agent.ctx.on"&&n.arguments[0].text===event).arguments[1].getText();
const handlers=load("function listeners(activation,wakeSettlement){return {claim:"+listen("agent/inbox/claimed")+",journal:"+listen("session/event")+"}}","listeners");
const service=methods(sub("index"),["sendMessage"]);
const defs=[`open Interrupt Relay
private def relayView (s : Option Relay.Receipt) := (s.map (fun r =>
  #[r.target.id,toString r.target.epoch,r.id,r.message.kind,r.message.form,r.message.senderId,r.message.prefixText,r.message.body])).getD #[]`];
const obs=oracle(out,"RelayObservations","Relay",defs);
const replay=require("./relay-replay-compare.cjs")(compiler,root,out,defs);
let serial=0;
const define=(ty,term)=>{const id="relayFixture"+(++serial);defs.push("private def "+id+" : "+ty+" := "+term);return id;};
async function run(variant,name){
  const f=context({}),sender=f.caller,target=f.child,body="payload "+name;
  let next=0;
  const messages=get(file("llm/llm/src/message.ts"),["createMessage","createUserMessage","CONTEXT_SUMMARY_MAX_CHARS","boundContextSummary"],
    {brandString:x=>x,deepFreeze,randomUUID:()=>"inbox-"+(++next)});
  const {createAgentMessage,createSettlementMessage}=get(sub("continuation-messages"),["agentMessageSource","createAgentMessage","settlementSummary","createSettlementMessage"],messages);
  const Impl=methods(src,["sendMessage","pathOf","deliverToMember","submitAdmitted","submitMaterialized","deliver","sendWaking","assertAdmitting","closingTeardownFor"],
    {SubagentError,activationAgent,requireLocalActivation,contentHasImage,agentAddress,createAgentMessage,...messages});
  const mgr=f.mgr;Object.assign(mgr,Object.fromEntries(Object.getOwnPropertyNames(Impl.prototype).filter(n=>n!=="constructor").map(n=>[n,Impl.prototype[n]])));
  f.rt.sendMessage=service.prototype.sendMessage;
  mgr.closingRoots=new Set();mgr.draining=false;mgr.wake=()=>{};
  const active=f.resident.get("B");active.path="branch";active.omitClosingText=false;
  const children=f.resident.get("C");
  const received=[],rows=[],nextSequence=new Set(),sessions=new Map();
  const aborted=variant==="target-aborted",phase=aborted?"running":"idle";
  for(const a of [f.rootAgent,f.caller,f.child]){
    const lanes={"next-turn":[],"next-step":[]};
    const session=Session.fromRestore(a.id,[],{id:a.id,version:4,createdAt:1700000000000,cwd:"/fixture",isSeeded:false},0,"detached");
    sessions.set(a,session);
    const inbox=Object.assign(new Inbox(),{readState:()=>lanes,dispatch:{emit(){}},session:{append(tag,data){
      const ev=session.append(tag,data), stored=ev.data.inserted[0];
      if(stored.id!=="earlier")rows.push([ev.type,String(ev.seq),ev.data.target,String(ev.data.start),stored.id,stored.source.kind,session.id]);
      lanes[data.target].splice(data.start,data.removedCount,...ev.data.inserted);return ev;
    }}});
    inbox.splice("next-turn",0,0,[{id:"earlier",role:"user",source:{kind:"user"},content:[{type:"text",text:"prior"}]}]);
    nextSequence.add(session.seq);
    const core=Object.assign(new Core(),{inbox,phase:{kind:phase,abort:{signal:{aborted}}},wakeDriver(){}});
    a.steer=m=>{
      if(variant==="throw")throw new SubagentError("inbox","CLOSED");
      core.steer(m);received.push([a,m]);
    };
  }
  if(variant==="sibling")children.ancestors=["R"];
  if(variant==="structured")children.structured={acceptsInput:()=>false};
  if(variant==="wrong-root")children.root={...f.rootAgent,epoch:99};
  const isCold=["unknown","cold","bad-chain","cold-final-error"].includes(variant);
  const coldChild="(⟨\"C\",some \"B\",some 1,1,[]⟩ : Observation)";
  const parents=define("Read","fun key => if key = \"B\" then some ⟨\"B\",some \"R\",some 1,1,[\"C\"]⟩ else if key = \"R\" then some ⟨\"R\",none,none,0,"+(variant==="bad-chain"?"[]":"[\"B\"]")+"⟩ else none");
  const coldTerm=isCold&&variant!=="unknown"?"(some ⟨"+agent(target)+","+coldChild+",["+parents+","+parents+"]⟩)":"none";
  if(isCold){
    f.resident.delete("C");
    mgr.trackStartup=(_root,sig,start)=>start(sig);
    mgr.requireSessionQuery=()=>({observeSession(id){
      if(variant==="unknown")throw Error("no history");
      const catalog=id==="B"?["C"]:id==="R"&&variant!=="bad-chain"?["B"]:[];
      return {header:{id,parentSession:id==="C"?"B":id==="B"?"R":undefined},
        inheritedEventCount:id==="R"?0:1,events:[{type:"inherited"},{type:"subagent/descriptor",data:{version:3,mode:"continuable",provider:"fixture",label:"child"}}],
        projections:{values:{subagent:id==="R"?undefined:{seq:1},subagentCatalog:catalog.map(id=>({id}))}},[Symbol.dispose](){}};
    }});
    mgr.materialize=async inputs=>{const act={...children,root:inputs.root,ancestors:inputs.ancestors};f.resident.set("C",act);return act;};
    mgr.accept=()=>{if(variant==="cold-final-error")throw new SubagentError("after callback","REJECTED");};
    mgr.dispose=async()=>{f.resident.delete("C");};
  }
  const world=()=>define("World","⟨"+f.stateTerm()+","+mgr.draining+",(fun a => "+[...mgr.closingRoots].map(a=>"a = "+agent(a)+" || ").join("")+"false),(fun id => if id = \"B\" then some \"branch\" else none),(fun _ => "+(f.resident.get("B")===active?1:2)+")⟩");
  const table=define("Catalog",catTerm(f.table)),before=world(),rounds=[];
  let prepared,iteration=0;
  const realLock=new ChildLock();
  mgr.locks={run(id,action){
    const entry=world();
    return realLock.run(id,async()=>{
      if(iteration++===0){
        if(variant==="stale")f.live.set("B",{...sender,epoch:27});
        if(variant==="rebind")f.resident.set("B",{...active,omitClosingText:false});
        if(variant==="stale-root")f.live.set("R",{...f.rootAgent,epoch:87});
        if(variant==="drain")mgr.draining=true;
        if(variant==="root-drain")mgr.closingRoots.add(f.rootAgent);
        if(variant==="caller-closes")active.closing=Promise.resolve();
        if(variant==="retry")children.closing={then(resolve){delete children.closing;resolve();}};
      }
      const cutoff=world();
      rounds.push(define("Round","⟨"+entry+","+cutoff+".state,"+cutoff+",true,"+coldTerm+","+(variant==="structured"?"(fun a => if a = "+agent(target)+" then some false else none)":"(fun _ => none)")+","+(variant!=="throw")+"⟩"));
      return action();
    });
  }};
  const tools=new Map(),signal=new AbortController().signal;
  apply({tools:{register(t){tools.set(t.name,t);}},systemPrompt:{getContextOrder(){},context(){}},subagents:{
    resolveName:(...args)=>f.rt.resolveName(...args),
    sendMessage:(...args)=>{if(variant==="early-stale")f.live.set("B",{...sender,epoch:28});prepared=world();return f.rt.sendMessage(...args);}
  }},{interrupt:false});
  let receipt;
  try{receipt=await tools.get("send_message").execute({agent:name,message:body},{agent:sender,signal});}
  catch(e){if(!(e instanceof SubagentError||e instanceof ToolContextUnavailableError))throw e;}
  assert.equal(received.length,receipt||variant==="cold-final-error"?1:0);
  const a=agent(sender),rs="["+rounds.join(",")+"]",id="inbox-2";
  const call=define("Call","⟨some "+a+","+before+".state,"+table+","+(prepared??before)+","+L(name)+","+L(body)+","+L(id)+","+rs+"⟩");
  const actual=[];
  if(received.length){
    const [[dest,msg]]=received;
    if(receipt)assert.equal(msg.id,receipt.messageId);assert.equal(msg.role,"user");assert.ok(Object.isFrozen(msg.source));
    actual.push(dest.id,String(dest.epoch),msg.id,msg.source.kind,msg.source.form,msg.source.senderSessionId,...msg.content.map(b=>b.text));
  }
  obs.observe("relayView "+call+".receipt",actual);
  assert.equal(nextSequence.size,1);
  const [seqBefore]=nextSequence;
  const placed="acknowledgedRow "+call+" [\"earlier\"] [] "+L(phase)+" "+aborted+" "+seqBefore;
  obs.observe("(("+placed+").map (fun p => #[p.2.event.tag,toString p.2.event.seq,p.2.target,toString p.2.start,p.1.id,p.1.message.kind,p.1.target.id])).toList.toArray",rows);
  if(received.length){const [[dest,msg]]=received;await replay.exercise(call,sessions.get(dest),msg,variant,name,seqBefore);}
  const changes=handlers(active,()=>{}),history=[];
  const sequence=name==="lead"&&variant==="normal"?["submit","unrelated","claim","tool/call"]:["submit","unrelated","tool/call","claim"];
  for(const event of sequence){
    if(event==="submit"){history.push("Input.tool "+call);}
    else if(event==="claim"){changes.claim();history.push("Input.claim");}
    else{changes.journal(null,{type:event});history.push("Input.journal "+L(event));}
    const termHistory="(["+history.join(",")+"].filterMap interpret)";
    obs.observe("remember ⟨"+a+",1⟩ "+termHistory,active.omitClosingText);
    if(variant==="rebind"&&event==="submit")obs.observe("remember ⟨"+a+",2⟩ "+termHistory,f.resident.get("B").omitClosingText);
    const report=createSettlementMessage(sender.id,"branch",{stopReason:"completed",output:[{type:"text",text:"closing"}]},true,active.omitClosingText);
    obs.observe("((ChildSettlement.notice ⟨\"run\",\"provider\",\"B\",\"R\",1,true⟩ (remember ⟨"+a+",1⟩ "+termHistory+") (⟨\"completed\",[⟨\"text\",\"closing\"⟩],none,none⟩ : ChildSettlement.Report Nat)).closing.map ChildSettlement.Block.text).toArray",
      report.content.filter(x=>x.text==="closing").map(x=>x.text));
  }
}
async function main(){
  for(const [v,n] of [["normal","lead"],["normal","child"],["normal","branch"],["normal","remote"],["normal","bad/path"],["unknown","child"],["cold","child"],["bad-chain","child"],["cold-final-error","child"],["target-aborted","child"],["sibling","child"],["stale","child"],["stale-root","child"],["rebind","lead"],["early-stale","lead"],["drain","lead"],["root-drain","child"],["caller-closes","child"],["structured","child"],["wrong-root","child"],["retry","child"],["throw","lead"]])await run(v,n);
  replay.finish();
  console.log("Relay: "+obs.write()+" source observations");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
