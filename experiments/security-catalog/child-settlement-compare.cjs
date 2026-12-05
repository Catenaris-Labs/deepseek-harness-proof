// Continue native capture histories through the manager's real close gate,
// teardown, parent routing, lifecycle emitter and receipt settlement.
const assert=require("node:assert/strict");
const {oracle,literal}=require("./oracle.cjs");
module.exports=function fixture(compiler,dsh,out,mintId=()=>"message") {
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const tree=name=>file("subagent/subagent/src/"+name+".ts");
  const defs=(src,names,env={})=>load(declarations(src,names),"({"+names.join(",")+"})",env);
  const msg=file("llm/llm/src/message.ts");
  const values=file("util/values/src/index.ts");
  const deepFreeze=defs(values,["deepFreeze"]).deepFreeze;
  const message=defs(msg,["CONTEXT_SUMMARY_MAX_CHARS","boundContextSummary","createMessage","createUserMessage"],
    {brandString:x=>x,randomUUID:mintId,deepFreeze});
  const {createSettlementMessage}=defs(tree("continuation-messages"),["settlementSummary","createSettlementMessage"],message);
  const {agentAddress}=defs(tree("names"),["agentAddress"],{ROOT_AGENT_NAME:"root"});
  const {activationAgent,captureLocalResult,requireLocalActivation}=defs(tree("activation"),["activationAgent","captureLocalResult","requireLocalActivation"],{
    finalAssistantOutput:es=>es[0].blocks,epochStopReason:es=>es[0].reason});
  const {createLifecycleEmitter}=defs(tree("lifecycle"),["createLifecycleEmitter","renderThrown"]);
  const Manager=methods(tree("manager"),["close","finishDisposal","wake","flushFinalState","notifySettlement",
    "runInfo","sendWaking","rootOf","closingTeardownFor","deliver"],{requireLocalActivation,captureLocalResult,activationAgent,agentAddress,
    createSettlementMessage,SubagentError:Error,FiberState:{ACTIVE:"active"},errorChain:String,failureMessage:String});
  const check=oracle(out,"ChildSettlementObservations","ChildSettlement",[
    "open ChildSettlement",
    "private def keys (k : Nat) : Option Nat := if k = 0 then none else some (if k = 3 then 8 else 7)",
    'private def ident : Identity := ⟨"run","local","child","parent",1,true⟩',
    'private def blocks : List Block := [⟨"text","last"⟩,⟨"text",""⟩,⟨"image",""⟩]',
    `private def view (history : List (StructuredCapture.Event Nat)) (reason mode : String)
        (readFailed disposed busyStep busyTurn active found same closing idle accepted caller omitText : Bool) :=
      let read : Except String (Report Nat) := if readFailed then .error "failed" else .ok (capturedReport keys history reason blocks)
      let s := settle ident read disposed busyStep busyTurn
      let registry := fun id => if id = "parent" && found then some (⟨active,if same then 1 else 2,closing,if idle then "idle" else "working"⟩ : Parent) else none
      let arm := route ident accepted (if caller then "caller" else "parent") registry
      let offered := notice ident omitText s.offered
      let val := fun (v : Option Nat) => (v.map toString).getD "absent"
      let received := match s.receipt with | .error _ => ["rejected","absent"] | .ok r => [r.reason,val r.value]
      let delivered := arm.isSome && mode != "sending-failed"
      let noticeFields := if delivered then [offered.sender,offered.reason,val offered.structured,toString offered.closing.length] else []
      ([s.ended.reason,toString (s.ended.lastAssistantMessage.getD []).length,arm.getD "absent",toString s.teardownFailed] ++ received ++ noticeFields).toArray`
  ]);
  const cases=[{}, {dispose:true},{dispose:true,step:true},{dispose:true,turn:true,reason:"aborted"},
    {throwRead:true},{throwRead:true,dispose:true},{stop:true,flushFail:true},{stop:true,idleFail:true},
    {accepted:false},{caller:true},{found:false},{active:false},{same:false},{closing:true},
    {idle:false},{sendFail:true},{omit:true},{reason:"refusal"}];
  async function compare(handle,history,cfg) {
    const {dispose=false,step=false,turn=false,throwRead=false,stop=false,idleFail=false,flushFail=false,
      accepted=true,caller=false,found=true,active=true,same=true,closing=false,idle=true,omit=false,
      sendFail=false,reason="completed"}=cfg;
    const logs=[],order=[],output=[{type:"text",text:"last"},{type:"text",text:""},{type:"image",data:"opaque"}];
    const fault=Error("result read failed"),settled=Promise.withResolvers();
    const receipt=settled.promise.then(data=>({data}),error=>({error}));
    let arm="absent",delivered,end,joined;
    function send(kind,m) {
      arm=kind;order.push("send");
      if(sendFail) throw Error("fixture delivery");
      cfg.forward?.(kind,m);
      delivered=m;
    }
    const root={id:"parent",ctx:{fiber:{state:active?"active":"inactive"}},session:{header:{}},status:idle?"idle":"working",
      inject:m=>send("inject",m),followup:m=>send("queue",m),steer:m=>send("steer",m)};
    const runRoot=same ? root : {id:"different"};
    const manager=new Manager(),logger={warn:m=>logs.push(m)};
    const agent={id:"child",session:{snapshotEvents:()=>{if(throwRead) throw fault;return [{blocks:output,reason}];}},
      inbox:{nextStep:step?[1]:[],nextTurn:turn?[1]:[]},cancel(){},
      whenIdle:async()=>{if(idleFail) throw fault;},
      ctx:{sessions:{flush:async()=>{if(flushFail) throw Error("flush");}}}};
    const activation={kind:"local",childId:"child",provider:"local",runId:"run",path:"child",ancestors:["ancestor","parent"],
      root:runRoot,accepted,delivery:caller?"caller":"parent",omitClosingText:omit,structured:handle,
      poke:Promise.withResolvers(),outputStart:0,handle:{agent,dispose:async()=>{order.push("dispose");if(dispose)throw Error("dispose");}},
      releaseSlot(){assert.ok(!manager.resident.has("child"));order.push("release");joined=manager.close(activation,()=>assert.fail("duplicate release"));},
      result:{resolve:v=>{order.push("resolve");settled.resolve(v);},reject:e=>{order.push("reject");settled.reject(e);}}};
    manager.ctx={logger,agents:{get:id=>id==="parent" && found ? root : undefined}};
    manager.closingRoots=new Set(closing?[root]:[]);
    manager.resident=new Map([["child",activation]]);
    if (cfg.resident) manager.resident.set(root.id,{kind:"local",handle:{agent:root},root:runRoot,
      closing:cfg.parentClosing ? Promise.resolve() : undefined,poke:Promise.withResolvers(),
      structured:{acceptsInput:()=>!cfg.inputClosed}});
    const emit=createLifecycleEmitter({logger,events:{dispatch:(_,args)=>{
      assert.strictEqual(args[0],runRoot);assert.equal(args[1],"subagent/end");
      return [()=>{throw Error("observer");},info=>{order.push("end");end=info;}];
    }}},x=>x);
    manager.host={identityOf:()=>undefined,emitLifecycle:emit};
    const complete=manager.close(activation,()=>manager.finishDisposal(activation,stop));
    assert.strictEqual(manager.close(activation,()=>assert.fail("second teardown")),complete);
    const teardown=await complete.then(()=>false,()=>true);
    const result=await receipt;
    assert.strictEqual(joined,complete);
    assert.deepEqual(order,["dispose","release",...(arm==="absent"?[]:["send"]),"end",result.error?"reject":"resolve"]);
    assert.deepEqual([end.runId,end.id,end.provider,end.parentSessionId,end.local],["run","child","local","parent",true]);
    assert.ok(!Object.hasOwn(end,"structured"));
    if (end.lastAssistantMessage) assert.deepEqual(end.lastAssistantMessage,output);
    if(result.error) assert.strictEqual(result.error,fault);
    if(delivered) {
      assert.equal(delivered.source.kind,"subagent-settled");
      assert.equal(delivered.source.form,"notice");
      assert.equal(delivered.role,"user");
      assert.ok(delivered.content.every(b=>b.type==="text" && b.text.length));
    }
    if (cfg.forward) return {arm,delivered,end,receipt:result};
    const val=v=>v===undefined?"absent":String(v.id);
    const actual=[end.stopReason,String(end.lastAssistantMessage?.length??0),arm,String(teardown),
      result.data?.stopReason??"rejected",val(result.data?.structured)];
    if(delivered) {
      const v=delivered.content.find(b=>b.text.startsWith("Structured result: "));
      actual.push(delivered.source.senderSessionId,delivered.source.stopReason,
        val(v ? JSON.parse(v.text.slice("Structured result: ".length)):undefined),String(delivered.content.filter(b=>b.text==="last").length));
    }
    check.observe("view ["+history.join(",")+"] "+literal(reason)+" "+literal(sendFail?"sending-failed":"sent")+" "+
      [throwRead||idleFail,dispose,step,turn,active,found,same,closing,idle,accepted,caller,omit].join(" "),actual);
  }
  return {drive:(handle,cfg)=>compare(handle,[],cfg),async inspect(handle,history){for(const cfg of cases) await compare(handle,history,cfg);},
    finish(){console.log("Recorded "+check.write()+" native child settlement observations.");}};
};
