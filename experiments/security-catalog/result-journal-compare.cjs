// Two independent batches may reuse a public call ID. Delay just the tool
// bodies to exercise both completion orders against one real in-memory Session.
module.exports=async function compare({compiler,dsh,out,Slot,defineTool,HarnessError}) {
  const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
  const {Session,version,createToolResultMessage}=require("./journal-session.cjs")(compiler,dsh);
  const {execute}=require("./waterfall-fixture.cjs")(compiler,dsh,createToolResultMessage);
  const q=JSON.stringify, json=v=>"(j "+q(q(v))+")", text=value=>[{type:"text",text:value}];
  const lines=["import ResultJournal","open HarnessSecurity ToolCompletion ResultJournal Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null",
    'private def single (_ : Nat) : List SlotReferences.Block := [⟨"shared","tool","{}"⟩]',
    "private def sourceRows (events : List (SlotReferences.Action Unit)) : List (List Nat) := " +
    "((SlotReferences.run single true (SlotReferences.initial 0) events).log.zipIdx).filterMap fun (r,j) => match r with " +
    "| .result _ _ _ refs => some (j :: refs.filterMap id) | _ => none",
    "private def observers : List (Json → Reaction) := [fun _ => .ok,fun _ => .throws \"observer\",fun _ => .rejects \"observer\"]"];
  const tick=()=>new Promise(resolve=>setImmediate(resolve));
  let batches=0, deliveriesSeen=0, published=0, checks=0;
  const guard=term=>{lines.push("#guard "+term);checks++;};
  async function run(modes,order) {
    const session=Session.fromRestore("fixture",[],{id:"fixture",version,createdAt:0,cwd:"/fixture",isSeeded:false},0,"detached");
    const pending=new Map(), minted=new Map(), notifications=new Map(), refs=new Map(), warnings=[];
    const starts=new Map();
    const spec=defineTool({name:"tool",description:"fixture",parameters:{},output:{schema:{type:"string"},
      render:()=>text("public"), presentationMeta:()=>null},
      execute:async(args,exec)=>{
        await new Promise(resolve=>pending.set(args.n,resolve));
        exec.deferContext({role:"user",content:text("context "+args.n)});
        if (modes[args.n]==="error") throw new HarnessError("tool failed","LOCAL");
        exec.concludeTurn();
        return "private "+args.n;
      }});
    const slot=Object.assign(new Slot(),{executionMode:()=>({kind:"parallel"}), get:()=>spec, resolveExecution:()=>spec,
      source:{},tools:{checkGuards:()=>undefined},canonicalResults:new WeakMap(),concludingExecutions:new WeakSet(),
      deferredContexts:new WeakMap(),contentProjectors:new WeakMap(),contentFinalizers:new WeakMap(),cancellationStates:new WeakMap()});
    const create=slot.createExecution.bind(slot);
    slot.createExecution=input=>{
      const result=create(input);
      assert.equal(result.kind,"ready");
      minted.set(input.arguments.n,result.exec);
      return result;
    };
    slot.ctx={logger:{warn:msg=>warnings.push(msg)},events:{dispatch:(mode,args)=>{
      const [,event,exec,record]=args;
      assert.equal(mode,"emit"); assert.equal(event,"tools/result"); assert.ok(Object.isFrozen(exec));
      const id=exec.arguments.n; assert.equal(minted.get(id),exec);
      const received=[]; notifications.set(id,received);
      return [0,1,2].map(i=>(e,r)=>{
        assert.equal(e,exec);assert.equal(r,record);
        received.push([id,r]);deliveriesSeen++;
        if(i===1)throw Error("observer");
        if(i===2)return Promise.reject(Error("observer"));
      });
    }},waterfall:async(_scope,event,e,next)=>{
      if(event==="tools/pre-execute")return {kind:"allow"};
      if(event==="tools/execute")return next();
      assert.equal(event,"tools/post-execute");
      return modes[e.arguments.n]==="block"?{kind:"block",feedback:text("policy")}:{kind:"accept"};
    }};
    const jobs=modes.map((mode,n)=>{
      const controller=new AbortController();
      if(mode==="skip")controller.abort();
      const agent={session:{append:(tag,data,options)=>{
        if(tag==="tool/result" && mode==="appendFailure")throw Error("fixture before append");
        const event=session.append(tag,data,options);
        if(tag==="tool/call")starts.set(n,event.seq);
        if(tag==="tool/result")refs.set(n,event);
        return event;
      }}};
      return execute({agent,signal:controller.signal,calls:[{name:"tool",id:"shared",arguments:q({n})}],
        ...(mode==="unlogged"?{}:{log:{turn:1,step:1}})},slot,()=>1).then(batch=>batch,e=>{
          assert.equal(mode,"appendFailure"); assert.match(String(e),/before append/);return undefined;
        });
    });
    await tick();
    for(const n of order) {
      session.append("session/title",{title:"unrelated"});
      if(modes[n]!=="skip") {assert.ok(pending.has(n));pending.get(n)();}
      await tick();
    }
    const outcomes=await Promise.all(jobs);
    assert.equal(warnings.length,2*notifications.size);
    assert.equal(new Set([...minted.values()].map(e=>e.token)).size,minted.size);
    for(const [n,mode] of modes.entries()) {
      const ctx=[{role:"user",content:text("context "+n)}];
      const expected=mode==="skip"?{isError:true,content:text("Error: tool call aborted before dispatch"),
        error:{message:"tool call aborted before dispatch",info:{name:"AbortError",code:"ABORTED_BEFORE_DISPATCH"}}}:
        mode==="block"?{isError:true,content:text("policy"),error:{message:"policy"}}:
        mode==="error"?{isError:true,content:text("Error: tool failed"),error:{message:"tool failed",info:{name:"HarnessError",code:"LOCAL"}},additionalContexts:ctx}:
        {isError:false,content:text("public"),value:"private "+n,meta:null,concludesTurn:true,additionalContexts:ctx};
      const record=mode==="skip"?"(decode ResultJournalFields.skipped)":"(decode "+json(expected)+")";
      const delivered=notifications.get(n)??[];
      if(mode==="skip") assert.equal(delivered.length,0);
      else {
        assert.equal(delivered.length,3);
        guard("toJson (deliveries "+n+' "tool" "shared" observers '+record+") == "+json(delivered));
      }
      if(outcomes[n]) {
        const entry=outcomes[n].results[0];
        assert.equal(entry.callId,"shared");
        if(mode!=="skip")assert.equal(entry.result,delivered[0][1]);
        guard("pack "+record+" == "+json(entry.result));
      }
      const ev=refs.get(n);
      // Project each batch independently. Events from its neighbour and from
      // title changes enter the existing scheduler proof as unrelated appends.
      const actions=[];
      for(const event of session.snapshotEvents()) {
        if(event.seq===starts.get(n)) {
          if(mode!=="skip") actions.push(".beginSlot (0,0)");
        } else if(event.seq===ev?.seq) {
          if(mode==="skip") actions.push(".skip (0,0) () true");
          else actions.push(".settle (0,0) ()",".commit 0 some");
        } else actions.push(".foreign");
      }
      if(mode==="appendFailure")actions.push(".settle (0,0) ()",".commit 0 (fun _ => none)");
      guard("toJson (sourceRows ["+actions.join(",")+"]) == "+json(ev?[[ev.seq,...ev.sourceEventSeqs]]:[]));
      if(mode==="unlogged"||mode==="appendFailure") { assert.equal(ev,undefined);continue; }
      assert.ok(ev);published++;
      const source=starts.get(n);assert.deepEqual(ev.sourceEventSeqs,[source]);assert.ok(source<ev.seq);
      assert.equal(session.snapshotEvents()[source].data.arguments,q({n}));
      const h="(⟨1,1,"+q(ev.data.message.id)+', "shared"⟩ : Header)';
      guard("row "+h+" "+record+" == "+json(ev.data));
    }
    batches+=modes.length;
  }
  for(const pair of [["ok","ok"],["ok","error"],["block","ok"],["appendFailure","ok"],["unlogged","ok"],["ok","skip"]])
    for(const order of [[0,1],[1,0]])await run(pair,order);
  fs.writeFileSync(path.join(out,"ResultJournalObservations.lean"),lines.join("\n")+"\n");
  console.log("DSH result journal:",batches,"batches,",deliveriesSeen,"observer deliveries,",published,"result rows,",checks,"Lean observations");
};
