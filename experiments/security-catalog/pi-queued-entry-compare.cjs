// Run the pinned nested runner, host, argument validator and extension wrappers.
// Fixture bodies record identity. Promise barriers control the registry updates.
const assert=require("node:assert/strict");
const {literal:L,oracle}=require("./oracle.cjs");
module.exports=async function compare({out,env,fixture}){
  const defs=[
    "open PiInvocation PiPendingTools PiQueuedEntry Lean",
    'private def cfg : Config := ⟨fun _ => false,false,fun _ => false,false,fun _ => false,fun _ => "direct"⟩',
    'private def cat (n : Nat) : Catalog := ⟨cfg,[⟨"hold",0,0⟩,⟨"probe",1,1⟩],if n == 1 then [] else [⟨"probe",n,n⟩],fun _ => false⟩',
    'private def base : Live := step ⟨cat 1,⟨[],[],[]⟩⟩ (.set ["hold","probe"])',
    'private def probeCall (id : String) : Call := ⟨"probe",0,id⟩',
    'private def refresh (n : Nat) : Action := .refresh (cat n) ⟨some ["hold","probe"],false⟩',
    'private def firstRecord := PiNestedReceipt.beginCall {} "queued-parent" "hold" '+L('{"count":0}'),
    'private def secondRecord := PiNestedReceipt.beginCall firstRecord.1 "queued-parent" "probe" '+L('{"count":0}'),
    'private def thirdRecord := PiNestedReceipt.beginCall secondRecord.1 "queued-parent" "probe" '+L('{"count":0}'),
    'private def labels := (PiNestedAudit.starts (thirdRecord.1.events thirdRecord.2.recorder)).map (fun x => [x.id,x.name,x.wire].toArray)',
    'private def dispatched := atDispatch base (probeCall secondRecord.2.id) false false (fun _ => true) [] [refresh 2]',
    "private def codec : Codec := ⟨fun t _ => some t.definition,fun _ raw => some raw⟩",
    "private def pass : Gates := ⟨false,true,true,false,false,false⟩",
    'private def result (e : Option PiInvocation.Entry) : Json := match e with | none => .null | some v => Json.arr #[toJson v.tool.definition,toJson v.id,toJson v.args]',
    "private def json (s : String) := (Json.parse s).toOption.getD .null",
  ];
  const check=oracle(out,"PiQueueObservations","PiQueuedEntry",defs);
  const j=v=>"(json "+L(JSON.stringify(v))+")";

  // Pause at both sides of the host's fresh lookup. All three probe definitions
  // are harmless, with distinct preparation and body tokens.
  async function queuedBinding(change, policy) {
    const rows=[],prepared=[],scope="queued-parent";
    function probe(token) {
      const def=fixture("probe",token,{},rows);
      def.executionMode="sequential";
      def.prepareArguments=()=>{ prepared.push(token); return {count:token}; };
      return def;
    }
    const hold=fixture("hold",0),held=Promise.withResolvers(),release=Promise.withResolvers();
    hold.executionMode="sequential";
    hold.execute=async()=>{held.resolve();await release.promise;return {content:[],details:{}};};
    const extra=[],{s,events}=env([hold,probe(1)],extra);
    const active=["hold","probe"];
    s.setActiveToolsByName(active);
    const first=s._executeNestedToolCall(scope,"hold",{count:0},{});
    await held.promise;
    const queueRead=Promise.withResolvers(),hookEntered=Promise.withResolvers(),resume=Promise.withResolvers();
    const read=s._getCallableTools.bind(s);
    s._getCallableTools=()=>{const result=read();queueRead.resolve();return result;};
    const signal=new AbortController();
    delete s._beforeToolCall;
    s._extensionRunner.hasHandlers=type=>type==="tool_call";
    s._extensionRunner.emitToolCall=async event=>{
      if (event.toolCallId!==scope+"/2") return {};
      assert.equal(event.parentToolCallId,scope);
      hookEntered.resolve(event.input);
      await resume.promise;
      return {block:policy==="block"};
    };
    const queued=s._executeNestedToolCall(scope,"probe",{count:0},{signal:signal.signal});
    await queueRead.promise;
    assert.deepEqual(prepared,[]);
    extra.push(probe(2));
    s._refreshToolRegistry({activeToolNames:active});
    release.resolve();
    const validated=await hookEntered.promise;
    assert.deepEqual(prepared,[2]);
    assert.deepEqual(rows,[]);
    if(change==="replace"){
      extra.splice(0,1,probe(3));
      s._refreshToolRegistry({activeToolNames:active});
    }else{
      s.setActiveToolsByName(["hold"]);
    }
    if(policy==="abort") signal.abort();
    resume.resolve();
    const [,result]=await Promise.all([first,queued]);
    assert.equal(result.isError,policy!=="allow");
    if(!result.isError) assert.equal(rows[0].args,validated);
    const fresh=await s._executeNestedToolCall(scope,"probe",{count:0},{});
    assert.equal(fresh.isError,change==="remove");
    assert.deepEqual(prepared,change==="replace"?[2,3]:[2]);
    const summary=s._nestedToolCalls.takeRecord(scope).calls;
    assert.equal(summary.complete,true);
    check.observe("labels.toArray",summary.calls.map(r=>[r.id,r.name,JSON.stringify(r.arguments)]));
    assert.deepEqual(summary.calls.map(r=>r.status),["ok",result.isError?"error":"ok",fresh.isError?"error":"ok"]);
    const later=change==="replace"?'[refresh 3]':'[.set ["hold"]]';
    const g="⟨false,true,true,"+(policy==="abort")+","+(policy==="block")+",false⟩";
    const frame='(advance (capture dispatched (probeCall secondRecord.2.id) true false codec) '+later+')';
    for(const [id,entry] of [
      [scope+"/2","finish "+frame+" "+g+" true"],
      [scope+"/3",'finish (capture '+frame+'.session (probeCall thirdRecord.2.id) true false codec) pass true'],
    ]) {
      const matches=rows.filter(row=>row.id===id);
      assert.ok(matches.length<=1);
      const event=events.filter(e=>e.toolCallId===id);
      assert.deepEqual(event.map(e=>[e.type,e.parentToolCallId]),[
        ["tool_execution_start",scope],["tool_execution_end",scope]]);
      assert.equal(event[1].isError,matches.length===0);
      const row=matches[0];
      check.observe("result ("+entry+") == "+j(row?[row.token,row.id,row.args.count]:null),true);
    }
  }

  // Observe queue ownership in a live parent and its real child. The parent
  // chooses its mode before the child's session-wide mode is installed.
  async function nestedScope(held,globalMode,perTool,present){
    const rows=[],outer=fixture("outer",0),probe=fixture("probe",1,{},rows);
    outer.executionMode=held?"sequential":"parallel";
    probe.executionMode=perTool?"sequential":"parallel";
    const {s}=env([outer,probe],[]);
    let sampling=false,previous,observation;
    const get=s._findLastAssistantMessage;
    s._findLastAssistantMessage=function(){
      if(!sampling)return get.call(this);
      const runner=s._nestedToolCalls;
      observation=[runner.queueTail!==previous,runner.scopes.get("root/1/1").holdsQueue];
      return present?get.call(this):undefined;
    };
    outer.execute=async id=>{
      s.agent.toolExecution=globalMode?"sequential":"parallel";
      const runner=s._nestedToolCalls;
      assert.equal(runner.scopes.get(id).holdsQueue,held);
      previous=runner.queueTail;
      sampling=true;
      const child=await s._executeNestedToolCall(id,"probe",{count:1},{});
      sampling=false;
      assert.equal(child.isError,!present);
      return {content:[],details:{}};
    };
    s._refreshToolRegistry({activeToolNames:["outer","probe"]});
    const parent=await s._executeNestedToolCall("root","outer",{count:0},{});
    assert.equal(parent.isError,false);
    const queue='(classify base (probeCall "root/1/1") '+held+" "+globalMode+" (fun _ => "+perTool+"))";
    check.observe(queue+".exclusive",observation[0]);
    check.observe(queue+".childHolds",observation[1]);
    check.observe('(finish (capture base (probeCall "root/1/1") '+present+' false codec) pass true).isSome',rows.length===1);
  }
  async function startEventChanges(change){
    const rows=[],extra=[],hold=fixture("hold",0),probe=fixture("probe",1,{},rows);
    const {s}=env([hold,probe],extra);
    s.setActiveToolsByName(["hold","probe"]);
    const paused=Promise.withResolvers(),release=Promise.withResolvers();
    const emit=s._extensionRunner.emit;
    s._extensionRunner.emit=async e=>{
      await emit(e);
      if(e.type==="tool_execution_start"){paused.resolve();await release.promise;}
    };
    let exclusive,previous;
    const get=s._findLastAssistantMessage;
    s._findLastAssistantMessage=()=>{
      exclusive=s._nestedToolCalls.queueTail!==previous;
      return get.call(s);
    };
    const task=s._executeNestedToolCall("start","probe",{count:1},{});
    await paused.promise;
    previous=s._nestedToolCalls.queueTail;
    if(change==="replace"){
      const replacement=fixture("probe",2,{},rows);
      replacement.executionMode="sequential";
      extra.push(replacement);
      s._refreshToolRegistry({activeToolNames:["hold","probe"]});
    }else if(change==="remove"){
      s.setActiveToolsByName(["hold"]);
    }
    release.resolve();
    const outcome=await task;
    assert.equal(outcome.isError,rows.length===0);
    const actions=change==="replace"?"[refresh 2]":change==="remove"?'[.set ["hold"]]':"[]";
    const call='(probeCall "start/1")', mode="(fun t => t.definition == 2)";
    check.observe("(classify (run base "+actions+") "+call+" false false "+mode+").exclusive",exclusive);
    const x="(atDispatch base "+call+" false false "+mode+" "+actions+" [])";
    const actual=rows[0];
    const argsCodec="(⟨fun _ n => some n,fun _ _ => some 1⟩ : Codec)";
    check.observe("result (finish (capture "+x+" "+call+" true false "+argsCodec+") pass true) == "+
      j(actual?[actual.token,actual.id,actual.args.count]:null),true);
  }
  for(const change of ["keep","replace","remove"])await startEventChanges(change);
  for(const change of ["replace","remove"])for(const policy of ["allow","block","abort"])await queuedBinding(change,policy);
  for(const held of [false,true])for(const global of [false,true])for(const tool of [false,true])for(const present of [false,true])
    await nestedScope(held,global,tool,present);
  console.log("Pi nested queue: 3 start-event changes, 6 suspended registry histories, 16 parent/child schedules,",check.write(),"observations");
};
