// Run the actual dispatcher, session hook and nested agent pipeline. Handlers
// and tool bodies are local callbacks with observable identities and effects.
const assert=require("node:assert/strict");
const {oracle,literal}=require("./oracle.cjs");
module.exports=async function compare({compiler,pi,out,env,fixture,loop}){
  const {file,declarations,load,methods}=require("./source-fixture.cjs")(compiler,pi);
  const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
  const tree=file("coding-agent/src/core/extensions/runner.ts");
  const snapshotEventHandlers=load(declarations(tree,["snapshotEventHandlers"]),"snapshotEventHandlers");
  const Runner=methods(tree,["hasHandlers","emitToolCall"],{snapshotEventHandlers});
  const stock=file("coding-agent/src/extensions/mcp/index.ts");
  const arrow=only(stock,n=>ts.isCallExpression(n)&&n.expression.getText()==="pi.on"&&n.arguments[0].text==="tool_call").arguments[1];
  const wait=decl(stock,"waitForServers").initializer;
  const loader=file("coding-agent/src/core/extensions/loader.ts");
  const on=only(loader,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="on"&&
    n.body.getText().includes("registeredHandler"));
  function apiFor(extension){
    return load("const api={"+on.getText()+"}","api",{extension,assertActive(){}});
  }
  const check=oracle(out,"PiToolPolicyObservations","PiToolPolicy",[
    "open PiInvocation PiToolPolicy",
    "private def invoke (h n : Nat) : Nat × Answer := (if h == 5 then n+1 else n,",
    "  match h with | 1 | 7 => .answer h false | 2 => .answer h true | 3 | 6 => .failed | _ => .skip)",
    "private def setup (ok : Bool) (groups : List (List Nat)) (n : Nat) := (n,if ok then some groups else none)",
    "private def refCode : PiToolPolicy.Reply → Nat | .returned r => r.getD 0 | .failed => 99",
    "private def body (route : PermissionEntry.PiRoute) (r : PiToolPolicy.Reply) (late : Bool) := (enter route [⟨\"probe\",11,11⟩] ⟨\"probe\",1,\"p/1\"⟩",
    "  (gates r (· == 2) false late false) ⟨fun _ a => some a,fun _ a => some a⟩ true).isSome",
    "private def answerCode : Answer → Nat | .failed => 99 | .skip => 0 | .answer ref _ => ref",
  ]);
  const groupTerm=groups=>"["+groups.map(group=>"["+group.join(",")+"]").join(",")+"]";
  let runs=0;
  async function exercise(groups,{snapshot=groups,contextFails=false,cancel=false,route="nested"}={}){
    const rows=[],probe=fixture("probe",11,{},rows);
    const {s}=env([probe],[]);
    s._applyToolLoadout(["probe"]);
    const ctl=new AbortController(),seen=[];
    const runner=s._extensionRunner;
    const ctx={};
    const replies=new Map([[1,{block:false}],[2,{block:true,reason:"local policy"}],[7,{}]]);
    let setups=0,eventRef,argsRef,replyCode,finalCount=1,mutated=false;
    let remove=[];
    function extensions(input){
      remove=[];
      return input.map(group=>{
        const ext={handlers:new Map()},api=apiFor(ext);
        for(const id of group)remove.push(api.on("tool_call",async (event,received)=>{
          assert.equal(received,ctx);
          if(!eventRef){eventRef=event;argsRef=event.input;}
          assert.equal(event,eventRef);
          assert.equal(event.input,argsRef);
          assert.equal(event.toolName,"probe");
          assert.equal(event.toolCallId,"p/1");
          assert.equal(event.parentToolCallId,route==="nested"?"p":undefined);
          assert.equal(event.input.count,finalCount);
          seen.push(id);
          switch(id){
            case 3: throw Error("local failure");
            case 6: throw "local non-Error failure";
            case 4:
              await Promise.resolve();
              // Replace the live arrays after snapshot creation, including
              // arrays for extensions whose turn is still ahead.
              for(const unsubscribe of remove)unsubscribe();
              runner.extensions.splice(0,runner.extensions.length,...extensions([[0]]));
              mutated=true;
              break;
            case 5: finalCount=++event.input.count; break;
            default: return replies.get(id);
          }
        }));
        return ext;
      });
    }
    runner.extensions=extensions(groups);
    runner.hasHandlers=Runner.prototype.hasHandlers;
    runner.emitToolCall=Runner.prototype.emitToolCall;
    runner.createContext=()=>{
      setups++;
      if(contextFails)throw Error("context unavailable");
      if(snapshot!==groups)runner.extensions=extensions(snapshot);
      return ctx;
    };
    delete s._beforeToolCall;
    const before=s._beforeToolCall.bind(s);
    s._beforeToolCall=async(...args)=>{
      try{
        const result=await before(...args);
        replyCode=result===undefined?0:[...replies].find(([,obj])=>obj===result)[0];
        if(cancel)ctl.abort();
        return result;
      }catch(err){
        assert.ok(err instanceof Error);
        replyCode=99;
        throw err;
      }
    };
    const original={count:"1"};
    if(route==="nested"){
      const outcome=await s._executeNestedToolCall("p","probe",original,{signal:ctl.signal});
      assert.equal(outcome.isError,rows.length===0);
    }else{
      s._installAgentToolHooks();
      const config={toolExecution:route==="serial"?"sequential":"parallel",beforeToolCall:s.agent.beforeToolCall};
      const call={type:"toolCall",id:"p/1",name:"probe",arguments:original};
      await loop.executeToolCalls({tools:s.agent.state.tools,messages:[]},{content:[call]},config,ctl.signal,async()=>{});
    }
    assert.ok(rows.length<=1);
    assert.equal(original.count,"1");
    if(rows.length && argsRef)assert.equal(rows[0].args,argsRef);
    if(mutated)assert.deepEqual(runner.extensions.map(ext=>ext.handlers.get("tool_call").length),[1]);
    const report="(dispatch "+groupTerm(groups)+" 1 (setup "+!contextFails+" "+groupTerm(snapshot)+") invoke)";
    check.observe("(registered "+groupTerm(groups)+")",setups===1);
    check.observe(report+".visited.toArray",seen);
    check.observe("refCode "+report+".reply",replyCode);
    check.observe(report+".heap",finalCount);
    check.observe("body ."+(route==="nested"?"direct":route)+" "+report+".reply "+cancel,rows.length===1);
    if(rows.length)assert.equal(rows[0].args.count,finalCount);
    runs++;
  }
  for(const groups of [[],[[],[]],[[0,0]],[[1,0],[7,0]],[[7],[1]],
    [[1,2,3],[5]],[[0],[3,2]],[[6],[1]],[[5,4],[5,1]],[[4,1],[2,5]],[[1,1],[1]],[[5],[0]]])
    await exercise(groups);
  await exercise([[1]],{contextFails:true});
  await exercise([],{contextFails:true});
  await exercise([[2]],{snapshot:[[],[1]]});
  await exercise([[1]],{snapshot:[]});
  await exercise([[5],[0]],{cancel:true});
  for(const route of ["serial","parallel"]){
    await exercise([[5,1],[0]],{route});
    await exercise([[1,2],[5]],{route});
    await exercise([[6],[1]],{route});
  }
  // Execute the exact built-in readiness callback, providing only its free
  // variables. No server is contacted. Test its result and exception paths.
  let stockCases=0;
  for(const [found,empty,lookupOk,scanOk,waitOk] of [
    [false,true,true,true,true],[true,true,true,true,true],[true,false,true,true,true],
    [true,false,false,true,true],[true,false,true,false,true],[true,false,true,true,false],
  ]){
    let output;
    const servers=empty?[]:[{ready:Promise.resolve(),entry:{name:"local"}}];
    const isEnabled=()=>{if(!scanOk)throw Error("registry");return true;};
    if(!waitOk)servers[0].ready={then:(_,reject)=>reject(Error("readiness"))};
    const waitForServers=load("const wait="+wait.getText(),"wait",{servers,isEnabled});
    const callback=load("const stockHook="+arrow.getText(),"stockHook",{
      pi:{getAllTools:()=>{if(!lookupOk)throw Error("lookup");return found?[{name:"probe"}]:[];}},
      servers,isEnabled,waitForServers,
      RESOURCE_TOOL_NAMES:new Set(["probe"]), toolOwners:new Map(),
    });
    try{output=await callback({toolName:"probe",input:{}},{signal:undefined});}
    catch{output=99;}
    assert.ok(output===99||output===undefined);
    check.observe("answerCode (mcpReadiness "+[found,empty,lookupOk,scanOk,waitOk].map(literal).join(" ")+")",output??0);
    const actualBodies=[],{s}=env([fixture("probe",11,{},actualBodies)],[]);
    s._applyToolLoadout(["probe"]);
    delete s._beforeToolCall;
    const runner=s._extensionRunner,extension={handlers:new Map()};
    apiFor(extension).on("tool_call",callback);
    runner.extensions=[extension];
    runner.hasHandlers=Runner.prototype.hasHandlers;
    runner.emitToolCall=Runner.prototype.emitToolCall;
    runner.createContext=()=>({signal:new AbortController().signal});
    const outcome=await s._executeNestedToolCall("p","probe",{count:1},{});
    assert.equal(outcome.isError,actualBodies.length===0);
    const stockAnswer="mcpReadiness "+[found,empty,lookupOk,scanOk,waitOk].map(literal).join(" ");
    const report="(dispatch [[1]] () (fun _ => ((),some [[1]])) (fun _ _ => ((),"+stockAnswer+")))";
    check.observe("body .direct "+report+".reply false",actualBodies.length===1);
    stockCases++;
  }
  console.log("Pi tool policy:",runs,"scheduler calls,",stockCases,"stock readiness cases,",check.write(),"observations");
};
