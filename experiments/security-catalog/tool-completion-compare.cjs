// Run the registry's real complete/postExecute/finish/notifyResult methods,
// including revalidation through createSuccessResult. Observers are in-memory
// callbacks. All policy decisions and diagnostics use ordinary fixture data.
const fs=require("node:fs");
const path=require("node:path");
const assert=require("node:assert/strict");
const q=JSON.stringify, list=xs=>"["+xs.join(",")+"]";
const json=v=>"(parseJson "+q(JSON.stringify(v))+")";
const blocks=xs=>list(xs.map(json));
const opt=v=>v===undefined?"none":"(some "+json(v)+")";
const term=(msg,info)=>"⟨"+q(msg)+","+opt(info)+"⟩";
const textBlock=text=>({type:"text",text});
const extra=[{role:"user",content:[textBlock("decision context")]}];
const oldContext={role:"user",content:[textBlock("deferred context")]};

module.exports=function install({out,Slot,defs,defineTool,errors,validate}) {
  const lines=["import ToolCompletion","open HarnessSecurity HarnessSecurity.ToolCompletion HarnessSecurity.SearchResult HarnessSecurity.Authorization HarnessSecurity.WebEgress Lean",
    ...defs.filter(line=>line.startsWith("private def "))];
  const echo=defineTool({name:"echo",description:"fixture",parameters:{},output:{schema:{type:"string"},
    render:(_args,v)=>[textBlock("render "+v)],presentationMeta:(_args,v)=>({preview:v})},execute:async()=>"old"});
  let count=0;
  async function check(slot,exec,prior,input,c={}) {
    const {mode="keep",project="none",final="none",cancel=false,invoked=true,postResult=true,
      hasTool=true,add=true,concludes=false}=c;
    const contexts=add?extra:[],id="completion-"+count;
    exec.callId=id;
    const errorsSeen=[],seen=[],events=[],callbacks=[];
    const tick=()=>new Promise(resolve=>setImmediate(resolve));
    const selectTransform=(name,tag)=>{
      if(tag==="none")return {lean:"(fun _ => .ok none)"};
      if(tag==="throw")return {js:()=>{throw Error(name+" failed");},lean:"(fun _ => .error "+term(name+" failed")+")"};
      return {js:(_exec,result)=>[...result.content,textBlock(name)],
        lean:"(fun r => .ok (some (r.content ++ [textBlock "+q(name)+"])))"};
    };
    const proj=selectTransform("project",project),fin=selectTransform("final",final);
    const feedback=[textBlock("policy denied"),{type:"image",mimeType:"image/png",data:"AA=="}];
    const blockInfo={name:"Policy",code:"DENIED"};
    let change=".keep",chosen,renderer="(fun _ => .error "+term("unused renderer")+")";
    const value=mode==="bad-value"?7:mode==="undefined-value"?undefined:"new";
    if(["value","bad-value","undefined-value"].includes(mode)){
      chosen={value};
      change="(.value "+opt(value)+")";
      let failure;
      if(!hasTool)failure=new errors.ToolNotFoundError(exec.name);
      else if(value===undefined)failure=new errors.ToolOutputError(exec.name,["value is not lossless JSON"]);
      else {
        const invalid=validate(echo.output.schema,value,"value");
        if(invalid.length)failure=new errors.ToolOutputError(exec.name,invalid);
      }
      renderer=failure?"(fun _ => .error "+term(failure.message,{name:failure.name,code:failure.code})+")":
        "(fun _ => .ok ⟨"+blocks([textBlock("render "+value)])+","+opt({preview:value})+","+concludes+"⟩)";
    } else if(mode==="both") {chosen={value:undefined,content:undefined};change=".both";}
    else if(mode==="content") {chosen={content:[textBlock("new presentation")]};change="(.content (some "+blocks(chosen.content)+"))";}
    else if(mode==="undefined-content") {chosen={content:undefined};change="(.content none)";}
    const policy=(r)=>{
      if(mode==="throw")throw Error("policy failed");
      if(mode==="block"||mode==="empty"||mode==="echo-block")return {kind:"block",
        feedback:mode==="echo-block"?r.content:mode==="empty"?[]:feedback,
        ...(mode==="empty"?{}:{info:blockInfo}),additionalContexts:contexts};
      return {kind:"accept",...chosen,additionalContexts:contexts};
    };
    const decision=mode==="throw"?"(fun _ => .error "+term("policy failed")+")":
      ["block","empty","echo-block"].includes(mode)?"(fun "+(mode==="echo-block"?"r":"_")+" => .ok (.block "+(mode==="echo-block"?"r.content":mode==="empty"?"[]":blocks(feedback))+
        " "+opt(mode==="empty"?undefined:blockInfo)+" "+blocks(contexts)+"))":
      "(fun _ => .ok (.accept "+change+" "+blocks(contexts)+"))";
    const carrier={};
    const signal=new AbortController();
    if(cancel)signal.abort();
    slot.cancellationStates=new WeakMap([[exec,{callerSignal:signal.signal,bodyInvoked:invoked}]]);
    slot.contentProjectors=new WeakMap();slot.contentFinalizers=new WeakMap();
    if(proj.js)slot.contentProjectors.set(exec,proj.js);
    if(fin.js)slot.contentFinalizers.set(exec,fin.js);
    slot.concludingExecutions=new WeakSet(concludes?[exec]:[]);
    if(exec.name==="echo")slot.resolveExecution=()=>hasTool?echo:undefined;
    slot.tools=carrier;
    slot.ctx={waterfall:async(receiver,name,arg,r,next)=>{
      assert.equal(receiver,carrier);assert.equal(name,"tools/post-execute");assert.equal(arg,exec);
      callbacks.push("decision");assert.deepEqual(await next(),{kind:"accept"});return policy(r);
    },logger:{warn:msg=>errorsSeen.push(msg)},events:{dispatch:(kind,args)=>{
      assert.equal(kind,"emit");assert.equal(args[0],carrier);assert.equal(args[2],exec);
      events.push(args[1]);
      return ["async","sync","ok"].map(action=>(arg,r)=>{
        assert.equal(arg,exec);assert.equal(r,args[3]);assert.ok(Object.isFrozen(arg));
        assert.ok(Object.isFrozen(r));assert.ok(Object.isFrozen(r.content));
        seen.push(r);
        if(action==="async")return Promise.reject(Error("async observer"));
        if(action==="sync")throw Error("sync observer");
      });
    }}};
    const returned=await slot.complete(exec,{kind:postResult?"post-result":"final-result",result:prior});
    await tick();
    assert.equal(events.length,1);assert.equal(seen.length,3);
    assert.ok(seen.every(r=>r===returned));
    assert.equal(callbacks.length,Number(postResult&&project!=="throw"));
    assert.equal(errorsSeen.length,2);
    const warnings=["async","sync","ok"].map(action=>errorsSeen.find(s=>s.endsWith(action+" observer")));
    const index=count++;
    const env="⟨"+[proj.lean,decision,renderer,fin.lean].join(",")+"⟩";
    const observers='[(fun _ => .rejects "async observer"),(fun _ => .throws "sync observer"),(fun _ => .ok)]';
    lines.push("private def outcome"+index+" := publish "+q(exec.name)+" "+q(id)+" "+observers+" (complete "+env+
      " "+postResult+" "+cancel+" "+invoked+" (decode "+input+"))");
    lines.push("#guard outcome"+index+" == ⟨"+q(events[0])+","+json(returned)+","+list(seen.map(json))+","+
      list(warnings.map(v=>v===undefined?"none":"(some "+q(v)+")"))+"⟩");
  }
  return {
    async fromSearch(slot,exec,record,term,n) {
      const input="(("+term+".finished.map (fun f => envelope f.result)).getD .null)";
      await check(slot,exec,record,input,
        n===0?{mode:"content",final:"append"}:n===4?{mode:"block"}:n===38?{cancel:true}:{mode:"echo-block",project:"append"});
    },
    async finish() {
      const cases=[{}, {mode:"block"},{mode:"empty"},{mode:"echo-block",project:"append",final:"append"},
        {mode:"block",final:"throw"},{mode:"content"},{mode:"undefined-content"},{mode:"both"},
        {mode:"value",concludes:true},{mode:"bad-value"},{mode:"undefined-value"},{mode:"value",hasTool:false},
        {mode:"throw"},{project:"throw",final:"append"},{cancel:true},{mode:"block",cancel:true},
        {cancel:true,invoked:false,final:"append"},{postResult:false,mode:"throw",project:"throw",final:"append"},
        {mode:"keep",add:false},{mode:"value",add:false},{mode:"echo-block",add:false}];
      for(const failed of [false,true])for(const priorContexts of [undefined,[],[oldContext]])for(const c of cases) {
        const prior={isError:failed,content:[textBlock("old")],meta:{previous:true},
          ...(failed?{error:{message:"failed"}}:{value:"old",concludesTurn:true}),
          ...(priorContexts===undefined?{}:{additionalContexts:priorContexts})};
        const exec={name:"echo",arguments:{},signal:new AbortController().signal,token:Symbol()};
        await check(Object.assign(new Slot(),{canonicalResults:new WeakMap()}),exec,prior,json(prior),c);
      }
      fs.writeFileSync(path.join(out,"ToolCompletionObservations.lean"),lines.join("\n")+"\n");
      console.log(count+" offline policy completions observed");
    }
  };
};
