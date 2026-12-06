// Drive the stock account listing callback with a real local credentials file.
// Buffer each offline response before delaying its delivery to the cache, so
// stale success and failure callbacks can be delivered in either order.
const assert=require("node:assert/strict");
const fs=require("node:fs/promises");
const {oracle,literal:L}=require("./oracle.cjs");
module.exports=function catalogChecks({compiler,dsh,out,open,account,authorizer,client,u,platform,connect}) {
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const listing=require("./listing-compare.cjs")({compiler,dsh,out});
  const tree=file("util/timeout/src/index.ts");
  const error=only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text==="TimeoutReason").getText();
  const helpers=["deadline","MAX_TIMER_DELAY_MS","assertTimerDelay"];
  const nativeDeadline=(fire,clear)=>load(error+"\n"+declarations(tree,helpers),"deadline",{setTimeout:fire,clearTimeout:clear});
  const defs=["open CatalogFlight ModelListing","set_option maxRecDepth 20000",
    'private def names (id : Nat) := [toString id]',
    'private def stateOf (s : State) := #[s.cache.generation,s.next,s.cache.busy.map (·+1) |>.getD 0,s.controller.map (·+1) |>.getD 0,s.cache.listing.getD 0]',
    'private def flags (s : State) := #[s.cache.scope.isSome,s.cache.settled,s.cache.failing,s.cache.closed]',
    'private def env (digest : String) : Env := ⟨catalogDefaultOrigin,fun _ => digest,[]⟩',
    'private def cred (text : String) := coldAuthorization text (fun _ => .grant "separate-api-key")'];
  const proof=oracle(out,"CatalogFlightObservations","CatalogFlight",defs);
  const origin="https://api.deepseek.com",key="deepseek-account-platform/default";
  let runs=0,seq=0;
  async function scenario(path,bytes,mode,order,failed) {
    const name="catalog"+(++runs)+"_",filename=path+"."+name;
    await fs.writeFile(filename,bytes,{mode:0o600});
    const local=open(filename); await local.refresh();
    const p=account(local),service=authorizer(local,p), mock=new u.MockAgent();
    mock.disableNetConnect(); connect(mock);
    mock.get(platform).intercept({path:/.*/,method:"POST"}).reply(200,{code:0,data:{biz_code:0,biz_data:{}}});
    const requests=[],timers=[],jobs=[],controllers=[];
    let clock=100,count=0,state=name+"init";
    defs.push("private def "+state+" : State := {}");
    const deadline=nativeDeadline(fn=>{const item={fn,live:true};timers.push(item);return item;},item=>{item.live=false;});
    mock.get(origin).intercept({path:"/models",method:"GET"}).reply(opts=>{
      const index=count++;
      requests.push([opts.method,new URL(opts.path,opts.origin).href,new Headers(opts.headers).get("x-dsh-auth-token")]);
      const fail=failed && index===0;
      return {statusCode:fail?503:200,data:JSON.stringify({data:[{id:String(index+1)}]})};
    }).persist();
    const ready=[];
    const gate=i=>(ready[i]??=Promise.withResolvers());
    const http=async(url,init)=>{
      const i=jobs.length,job={gate:Promise.withResolvers(),signal:init.signal,redirect:init.redirect};
      jobs.push(job);
      try {
        const res=await fetch(url,{...init,dispatcher:mock}), text=await res.text();
        gate(i).resolve();
        await job.gate.promise;
        return new Response(text,{status:res.status});
      } catch(e){gate(i).reject(e);throw e;}
    };
    const {cache,settings,digest}=listing.accountCache(service,http,deadline,()=>clock);
    // The stock discovery guard is executed against the cache. Map the
    // successful catalog to ids; badge presentation is a separate projection.
    const accountTree=file("llm/llm-deepseek-account/src/index.ts");
    const discoverExpr=only(accountTree,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="discoverModels").initializer;
    const discover=load("const discover="+discoverExpr.getText(),"discover",{settings:()=>({catalog:settings}),catalog:cache,
      discovered:view=>({catalog:{offered:view.listing.entries.map(e=>e.id),badges:new Map()}}),
      catalogModelInfo:(_provider,model)=>model});
    function observe() {
      const cur=cache.current(),controller=cache.request?controllers.indexOf(cache.request)+1:0;
      proof.observe("stateOf "+state,[cache.generation,jobs.length,cache.inflight?jobs.findIndex(j=>j.promise===cache.inflight)+1:0,
        controller,cur.listing?Number(cur.listing.entries[0].id):0]);
      proof.observe("flags "+state,[cur.authenticated,cache.settledAt!==undefined,cache.failing,cache.closed]);
      proof.observe(state+'.cache.scope.toList.flatMap (fun scope => scope.splitOn "\\n") |>.toArray',cache.scope===undefined?[]:cache.scope.split("\n"));
      for(const j of jobs)proof.observe("loadAborted "+state+" "+j.term+" "+settings.timeoutMs+" "+!!j.timedOut,j.signal.aborted);
    }
    function transition(expr) {
      const next=name+"s"+seq++;
      defs.push("private def "+next+" := "+expr);
      state=next;
    }
    function access(doc,digestValue,aborted=false) {
      const a=name+"a"+seq++, age=cache.settledAt===undefined?0:clock-cache.settledAt;
      defs.push("private def "+a+" := enter "+state+" (env "+L(digestValue)+") (cred "+JSON.stringify(doc)+") ("+age+") "+settings.maxAgeMs+" "+aborted);
      transition(a+".state");return a;
    }
    async function start(doc,token) {
      const i=jobs.length,a=access(doc,digest({"x-dsh-auth-token":token}));
      const waiting=cache.view(settings);
      await gate(i).promise;
      const j=jobs[i];
      j.promise=cache.inflight; controllers.push(cache.request); j.term=name+"job"+i;
      defs.push("private def "+j.term+" : Ticket := "+a+".ticket.get!");
      proof.observe(a+".ticket.isSome",true);
      proof.observe("("+a+".http.map (fun h => #[h.verb,h.url,h.redirect])).toList.toArray",[[...requests[i].slice(0,2),j.redirect]]);
      assert.equal(requests[i][2],token);
      observe(); return {waiting,i};
    }
    async function finish(handle) {
      const j=jobs[handle.i];j.gate.resolve();await j.promise;
      transition("(step (step "+state+" (.settle "+j.term+" "+(failed&&handle.i===0?"none":"(some "+(handle.i+1)+")")+")) (.clean "+j.term+"))");
      observe();
      const v=await handle.waiting;
      proof.observe("("+state+".cache.listing.toList).toArray",v.listing?[Number(v.listing.entries[0].id)]:[]);
    }
    try {
      const token=(await local.readRecord(key)).payload.token,first=await start(bytes,token);
      // Another view shares the first promise. Cancelling only that waiter
      // leaves its application-level request and deadline undisturbed.
      const sharing=Promise.withResolvers(),startLoad=cache.start;
      cache.start=function(...args) {
        const run=startLoad.apply(this,args);
        sharing.resolve({run});
        return run;
      };
      const waiter=new AbortController(), joined=cache.view(settings,waiter.signal);
      try {
        assert.equal((await sharing.promise).run,jobs[first.i].promise);
        waiter.abort();
        await assert.rejects(joined);
      } finally {
        delete cache.start;
      }
      const a=access(bytes,digest({"x-dsh-auth-token":token}));
      proof.observe(a+".http.isSome",jobs.length!==1);observe();
      if(mode==="timeout") {
        assert.ok(timers[0].live);timers[0].fn();jobs[0].timedOut=true;observe();
      }
      if(mode==="dispose") {
        const disposal=cache.dispose();transition("step "+state+" .dispose");observe();await finish(first);await disposal;
      } else if(mode==="invalidate") {
        cache.invalidate();transition("step "+state+" .invalidate");observe();
        const second=await start(bytes,token);
        if(order==="old"){await finish(first);await finish(second);}else{await finish(second);await finish(first);}
      } else {
        await p.signOut(client);await Promise.all(p.revocations);
        const reopened=open(filename);await reopened.refresh();p.ctx.credentials=reopened;
        const doc=await fs.readFile(filename,"utf8");assert.equal(await reopened.readRecord(key),undefined);
        const before=jobs.length,clear=access(doc,"");
        const choices=await discover("account");
        proof.observe("("+clear+".state |> fun s => offered s names).toArray",choices);
        proof.observe(clear+".http.isSome",jobs.length!==before);observe();
        if(mode==="replace" || mode==="same-token") {
          const t=mode==="same-token"?token:"next-catalog-account";
          await reopened.modifyRecord(key,()=>({kind:"grant",payload:{version:1,token:t,issuer:platform}}));
          const second=await start(await fs.readFile(filename,"utf8"),t);
          if(order==="old"){await finish(first);await finish(second);}else{await finish(second);await finish(first);}
        } else await finish(first);
      }
    } finally {
      for(const j of jobs)j.gate.resolve();
      await cache.dispose();await mock.close();
    }
  }
  return {async check(path,bytes) {
    for(const mode of ["logout","replace","same-token","invalidate","dispose","timeout"])
      for(const order of (["replace","same-token","invalidate"].includes(mode)?["old","new"]:["old"]))
        for(const fail of [false,true])await scenario(path,bytes,mode,order,fail);
  },write(){console.log("Catalog flight:",runs,"histories,",proof.write(),"observations");}};
};
