// Run the pinned listener, registration/report, session fold and agent cancellation
// together. Cordis lifecycle, registry contents and the append-only log are inputs.
const assert = require("node:assert/strict");
module.exports=function taskChecks({compiler,dsh,out}) {
  const {ts,only,decl} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const {oracle,literal} = require("./oracle.cjs");
  const policy=file("llm/llm-deepseek-account/src/account-tasks.ts");
  const core=file("core/agent-loop/src/agent.ts");
  const plugin=file("llm/llm-deepseek-account/src/index.ts");
  const service=file("account/deepseek-account/src/index.ts");
  const route="deepseek-account",hook="deepseek-account/signed-out";
  const routes=[route,"deepseek-api-key",""];
  const definitions=["open AccountTasks","set_option maxRecDepth 20000",
    "private def disk : SecretFile.Host := ⟨true,some ⟨[1,2,3,4,5,6],rfl⟩,true,false,fun _ => none,true⟩",
    'private def reasons (xs : List AccountTasks.Task) := (xs.map fun a => a.reason.getD "").toArray',
    'private def retained (a : AccountTasks.Task) := #[a.inbox.toArray,a.unadmitted.toArray]',
    'private def flags (a : AccountTasks.Task) := #[a.restore,a.wake]'];
  const proof=oracle(out,"AccountTasksObservations","AccountTasks",definitions);
  const policyNames=["isRunningAccountTask","cancelAccountTasks","installAccountTaskCancellation"];
  class LlmError extends Error {}
  const {installAccountTaskCancellation,cancelAccountTasks}=load(declarations(policy,policyNames),"({installAccountTaskCancellation,cancelAccountTasks})",{LlmError});
  const loopGetter=only(core,n=>ts.isGetAccessorDeclaration(n)&&n.name.getText()==="status");
  const Loop=load("class Loop {"+loopGetter.getText()+"\n"+decl(core,"cancel").getText()+"}","Loop");
  const Session=methods(file("core/session/src/index.ts"),["requestContext"],{deepFreeze:Object.freeze});
  const Registry=methods(file("core/agent/src/index.ts"),["list"]);
  const Account=methods(service,["publishSignedOut","hasRunningAccountTasks","registerRunningTaskReport"],{Remote:()=>{}});
  const ctxNode=decl(core,"requestContext");
  const statements=ctxNode.parent.parent.parent.statements;
  const start=statements.findIndex(s=>s.getText().startsWith("const requestContext:"));
  assert.ok(start>=0);
  const bind=load("function bind(session,config,contextWindow,systemPromptUpdate){"+
    statements.slice(start,start+3).map(s=>s.getText()).join("\n")+"}","bind");
  const resolveAuth=decl(plugin,"resolveAuth").initializer.getText();
  function mountedContext(registry,acc) {
    const events=new Map(),cleanup=[];
    const ctx={agents:registry,deepseekAccount:acc,get:name=>name==="agents"?registry:undefined,
      inject:(_names,fn)=>fn(ctx),on:(key,fn)=>events.set(key,fn),emit:key=>events.get(key)?.(),
      effect:fn=>cleanup.push(fn())};
    return {ctx,detach(){events.clear();for(const f of cleanup)f();}};
  }
  const list=xs=>"["+xs.join(",")+"]";
  const opt=x=>x===undefined?"none":"(some "+literal(x)+")";
  const reason=a=>a.phase.abort?.signal.reason?.reason ?? "";
  function state(id,kind,history,pre) {
    const session=Object.assign(new Session(),{log:[],contextFoldSeq:0,
      append(type,data){this.log.push({type,data});}});
    for(const [i,p] of history.entries()){
      if(i%2===0)session.requestContext();
      if(p===null)session.append("developer/message",{provider:route});
      else {
        const before=session.log.length,previous=session.requestContext();
        bind(session,{provider:p,model:"m"},undefined,undefined);
        proof.observe("Pure.taskContextWrite "+!!previous+" "+literal(previous?.provider??"")+" "+literal(p)+" false",
          session.log.length>before);
      }
    }
    const a=Object.assign(new Loop(),{id,session,inbox:new Set([id,90]),unadmitted:new Set([id+10]),
      phase:{kind,abort:new AbortController(),restoreOnAbort:id%2===0,wakeRequested:id%3===0}});
    if(pre)a.phase.abort.abort({kind:"user",reason:"earlier"});
    const name="task"+id;
    definitions.push("private def "+name+" : AccountTasks.Task := ⟨"+[id,"."+kind,"none",
      list(history.map(p=>opt(p??undefined))),opt(pre?"earlier":undefined),
      list([...a.inbox]),list([...a.unadmitted]),a.phase.wakeRequested,a.phase.restoreOnAbort].join(",")+"⟩");
    proof.observe("((latest none "+list(history.map(p=>opt(p??undefined)))+").toList).toArray",
      session.requestContext()?[session.requestContext().provider]:[]);
    return {a,name};
  }
  let id=0,runs=0,logouts=0;
  async function run() {
    for(const installed of [false,true])for(const fallback of ["none","already","during","throws"]) {
      const registry=Object.assign(new Registry(),{store:new Map()});
      const acc=Object.assign(new Account(),{signedOut:new AbortController(),runningTaskReports:new Set()});
      const {ctx,detach}=mountedContext(registry,acc);acc.ctx=ctx;
      const saved=acc.signedOut.signal;
      const objects=[],observedCalls=[],order=[];
      for(const kind of ["idle","maintenance","running"])for(const h of [[],[null],[route,null],[route,routes[1]],[routes[1],route],[route,route],[""]]) {
        const entry=state(++id,kind,h,id%2===1),{a}=entry;
        const cancel=a.cancel.bind(a);
        a.cancel=(cause,opts)=>{observedCalls.push(a.id);assert.deepEqual(cause,{kind:"hook",reason:hook});
          assert.deepEqual(opts,{keepInbox:true});cancel(cause,opts);};
        a.phase.abort.signal.addEventListener("abort",()=>order.push(saved.aborted));
        registry.store.set(a.id,{agent:a});objects.push(entry);
      }
      installAccountTaskCancellation(ctx,route);
      if(!installed)detach();
      const name="roster"+runs,post="after"+runs;
      definitions.push("private def "+name+" := "+list(objects.map(x=>x.name)));
      const on='onNotice '+installed+' true "'+route+'" '+name;
      definitions.push("private def "+post+" := ("+on+").2");
      proof.observe('('+installed+' && report "'+route+'" '+name+')',acc.hasRunningAccountTasks());
      acc.publishSignedOut();
      proof.observe("("+on+").1.toArray",observedCalls);
      proof.observe("reasons "+post,objects.map(x=>reason(x.a)));
      assert.equal(saved.aborted,true);assert.ok(order.every(already=>!already));
      // A request may outlive its plugin. Run the original onRequestError before
      // and after reject() retires its own credential, including a rejected cleanup.
      const ctl=new AbortController();
      if(fallback==="already")ctl.abort();
      const credential={revoked:ctl.signal,reject:async()=>{
        if(fallback==="during"||fallback==="throws")ctl.abort();
        if(fallback==="throws")throw new Error("fixture cleanup");
      }};
      const resolve=load("const resolve="+resolveAuth,"resolve",{requestCredential:async()=>credential,LlmError,
        signedOutMidRequest:e=>e,QUOTA_EXCEEDED_CODE:"quota",cancelAccountTasks,ctx,PROVIDER:route});
      const authorized=await resolve({baseURL:"local"},"local");
      const error=Object.assign(new LlmError(),{failure:{status:401}});
      observedCalls.length=0;
      if(fallback==="throws")await assert.rejects(authorized.onRequestError(error),/fixture cleanup/);
      else await authorized.onRequestError(error);
      const retry='afterError '+ctl.signal.aborted+' "'+route+'" (some '+post+')';
      proof.observe("("+retry+").1.toArray",observedCalls);
      proof.observe("reasons ("+retry+").2",objects.map(x=>reason(x.a)));
      for(const [i,{a}] of objects.entries()) {
        const result="(("+retry+").2["+i+"]!)";
        proof.observe("retained "+result,[[...a.inbox],[...a.unadmitted]]);
        proof.observe("flags "+result,[a.phase.restoreOnAbort,a.phase.wakeRequested]);
      }
      runs++;
    }
    // The confirmation is sampled before sign-out. Exercise both directions of
    // a route change, plus a same-provider metadata change that appends an event.
    for(const [before,after] of [[route,routes[1]],[routes[1],route],[route,route]]) {
      const registry=Object.assign(new Registry(),{store:new Map()});
      const acc=Object.assign(new Account(),{signedOut:new AbortController(),runningTaskReports:new Set()});
      const {ctx}=mountedContext(registry,acc);acc.ctx=ctx;
      installAccountTaskCancellation(ctx,route);
      const {a,name}=state(++id,"running",[before],false);
      registry.store.set(a.id,{agent:a});
      proof.observe('report "'+route+'" ['+name+']',acc.hasRunningAccountTasks());
      const length=a.session.log.length;
      bind(a.session,{provider:after,model:"updated"},8192,"fixed");
      proof.observe('Pure.taskContextWrite true '+literal(before)+' '+literal(after)+' true',a.session.log.length>length);
      const projected="updated"+id;
      definitions.push("private def "+projected+" := {"+name+" with unseen := "+name+".unseen ++ bindingEvent (some "+literal(before)+") "+literal(after)+" true}");
      proof.observe('report "'+route+'" ['+projected+']',acc.hasRunningAccountTasks());
      acc.publishSignedOut();
      proof.observe('reasons (onNotice true true "'+route+'" ['+projected+']).2',[reason(a)]);
      runs++;
    }
    // The registry yields a fresh array of live objects. A synchronous abort
    // observer changes the route of the next object and registers a third one.
    {
      const registry=Object.assign(new Registry(),{store:new Map()});
      const acc=Object.assign(new Account(),{signedOut:new AbortController(),runningTaskReports:new Set()});
      const {ctx}=mountedContext(registry,acc);acc.ctx=ctx;
      const first=state(++id,"running",[route],false), second=state(++id,"running",[route],false);
      const added=state(++id,"running",[route],false),called=[];
      for(const entry of [first,second,added]) {
        const a=entry.a,cancel=a.cancel.bind(a);
        a.cancel=(cause,options)=>{called.push(a.id);cancel(cause,options);};
      }
      registry.store.set(first.a.id,{agent:first.a});registry.store.set(second.a.id,{agent:second.a});
      first.a.phase.abort.signal.addEventListener("abort",()=>{
        bind(second.a.session,{provider:routes[1],model:"m"},undefined,undefined);
        registry.store.set(added.a.id,{agent:added.a});
      });
      installAccountTaskCancellation(ctx,route);
      const atVisit="liveReads";
      definitions.push("private def "+atVisit+" := ["+first.name+", {"+second.name+" with unseen := "+
        second.name+".unseen ++ [some "+literal(routes[1])+"]}]");
      acc.publishSignedOut();
      proof.observe('calls "'+route+'" '+atVisit+' |>.toArray',called);
      proof.observe('reasons (onNotice true true "'+route+'" '+atVisit+').2',[reason(first.a),reason(second.a)]);
      proof.observe("reasons ["+added.name+"]",[reason(added.a)]);
      // Draining a request after the agent service detached sees no registry.
      const lookups=[];
      const base={get:key=>{lookups.push(key);return undefined;}};
      called.length=0;
      cancelAccountTasks(base,route);
      assert.deepEqual(lookups,["agents"]);
      proof.observe('(afterError true "'+route+'" none).1.toArray',called);
      runs++;
    }
  }
  function attachToLogout(service) {
    const sample=[state(++id,"running",[routes[1],route],false),state(++id,"running",[route,routes[1]],false)];
    const registry=Object.assign(new Registry(),{store:new Map(sample.map(x=>[x.a.id,{agent:x.a}]))});
    const reports=Object.assign(new Account(),{runningTaskReports:new Set()});
    const {ctx}=mountedContext(registry,reports);
    installAccountTaskCancellation(ctx,route);
    const original=service.ctx.emit.bind(service.ctx), saved=service.signedOut.signal,seen=[];
    for(const {a} of sample) {
      const cancel=a.cancel.bind(a);
      a.cancel=(cause,opts)=>{seen.push(a.id);assert.equal(saved.aborted,false);cancel(cause,opts);};
    }
    service.ctx.emit=name=>{original(name);ctx.emit(name);};
    return ({captured,locked,ready,after})=>{
      const notice="(AccountFlight.reachesNotice "+JSON.stringify(captured)+" "+JSON.stringify(locked)+
        ' "parent" "file" true '+ready+" true "+after+" true true disk)";
      const effect='onNotice true '+notice+' "'+route+'" '+list(sample.map(x=>x.name));
      proof.observe("("+effect+").1.toArray",seen);
      proof.observe("reasons ("+effect+").2",sample.map(x=>reason(x.a)));
      proof.observe(notice,saved.aborted);
      logouts++;
    };
  }
  return {run,attachToLogout,write(){
    console.log("Account task cancellation:",runs,"listener/error schedules,",logouts,"file-backed logouts,",id,"task instances,",proof.write(),"observations");
  }};
};
