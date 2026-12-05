// Two independent batches may reuse a public call ID. Delay just the tool
// bodies to exercise both completion orders against one real in-memory Session.
module.exports=async function compare({compiler,dsh,out,Slot,defineTool,HarnessError,util}) {
  const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
  const fixture=require("./session-format-fixture.cjs")(compiler,dsh);
  const {createToolResultMessage}=fixture;
  const source=require("./source-fixture.cjs")(compiler,dsh);
  const io=require("./posix-journal-fixture.cjs")(compiler,dsh,fixture,source);
  const {execute,installCheckpoint}=require("./waterfall-fixture.cjs")(compiler,dsh,createToolResultMessage);
  const open=require("./sdk-journal-fixture.cjs")({...source,...io,fixture,installCheckpoint,util,out,compiler,dsh});
  const q=JSON.stringify, json=v=>"(j "+q(q(v))+")", text=value=>[{type:"text",text:value}];
  const lines=["import ResultJournal","open HarnessSecurity ToolCompletion ResultJournal Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null",
    'private def single (_ : Nat) : List SlotReferences.Block := [⟨"shared","tool","{}"⟩]',
    "private def sourceRows (events : List (SlotReferences.Action Unit)) : List (List Nat) := " +
    "((SlotReferences.run single true (SlotReferences.initial 0) events).log.zipIdx).filterMap fun (r,j) => match r with " +
    "| .result _ _ _ refs => some (j :: refs.filterMap id) | _ => none",
    "private def observers : List (Json → Reaction) := [fun _ => .ok,fun _ => .throws \"observer\",fun _ => .rejects \"observer\"]"];
  const cold=["import ResultReadback","open HarnessSecurity ToolCompletion ResultJournal ResultReadback Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null",
    "private def layout (callSeq callTime resultTime : Nat) (uuid : String) : Layout := "+
    '⟨fun _ => ⟨1,1,uuid,"shared"⟩,fun n => if n=callSeq then callTime else resultTime,fun _ => .null⟩'];
  const recovery=["import RecoveryClaim","open HarnessSecurity RecoveryClaim Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null",
    "private def report (events : List Json) : Option (List Json) := do",
    "  let output ← ColdRestore.repair events",
    '  return (claims "shared" events output).map (fun c => toJson [toJson c.id,toJson c.code,c.content,c.references])'];
  const classifications={TOOL_NOT_STARTED:0,TOOL_OUTCOME_UNKNOWN:0,settled:0};
  const resumed=["import ResumeStability","open HarnessSecurity ResumeStability Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null"];
  let resumeCount=0;
  async function compareRecovery(rows,expectedCode,live) {
    const {before,first,second}=await live.resumeCopy();
    assert.deepEqual(before,rows);
    const input="h"+resumeCount, stored="r"+resumeCount;
    resumed.push("private def "+input+" : List Json := ["+rows.map(json).join(",")+"]",
      "private def "+stored+" : List Json := "+input+" ++ ["+first.slice(rows.length).map(json).join(",")+"]",
      "#guard history "+input+" "+json(first.at(-1).time)+" == some "+stored,
      "#guard history "+stored+" Json.null == some "+stored);
    assert.deepEqual(first,second);
    resumeCount++;
    assert.deepEqual(first.slice(0,rows.length),rows);
    const actual=first.slice(rows.length).filter(e=>e.type==="tool/result");
    assert.deepEqual(actual,fixture.interruptedTurnClosers(rows).filter(e=>e.type==="tool/result"));
    assert.equal(actual.length,expectedCode?1:0);
    if(expectedCode) {
      assert.equal(actual[0].data.error.code,expectedCode);
      if(expectedCode==="TOOL_OUTCOME_UNKNOWN") {
        const start=rows.findLast(e=>e.type==="tool/call" && e.data.callId==="shared");
        assert.deepEqual(actual[0].sourceEventSeqs,[start.seq]);
      } else assert.ok(!Object.hasOwn(actual[0],"sourceEventSeqs"));
    }
    classifications[expectedCode??"settled"]++;
    const fields=actual.map(e=>[e.data.message.toolCallId,e.data.error.code,e.data.message.content,e.sourceEventSeqs??null]);
    recovery.push("#guard (report ["+rows.map(json).join(",")+"]).map toJson == some "+json(fields));
  }
  let reopens=0, pairs=0, coldChecks=0, physicalRuns=0, preBodyReads=0;
  const coldGuard=term=>{cold.push("#guard "+term);coldChecks++;};
  const tick=()=>new Promise(resolve=>setImmediate(resolve));
  let batches=0, deliveriesSeen=0, published=0, checks=0;
  const guard=term=>{lines.push("#guard "+term);checks++;};
  async function run(modes,order,compression) {
    const header={id:"fixture",version:fixture.session.SESSION_FORMAT_VERSION,createdAt:0,cwd:"/fixture",isSeeded:false};
    if(!compression) {
      const detached=fixture.Session.fromRestore(header.id,[],header,0,"detached");
      return runLive(modes,order,{current:detached},false);
    }
    const web={};
    const live=await open(header,undefined,web,false,compression,false);
    try { await runLive(modes,order,live,true,web); } finally { await live.close(); }
  }
  async function runLive(modes,order,live,physical,web) {
    const session=live.current,cuts=[];
    async function checkpoint(expectedCode) {
      const rows=await live.flushRead();
      assert.deepEqual(rows,session.snapshotEvents());
      cuts.push(rows);reopens++;
      await compareRecovery(rows,expectedCode,live);
    }
    const pending=new Map(), minted=new Map(), notifications=new Map(), refs=new Map(), warnings=[];
    const starts=new Map();
    const entered=[];
    const bodyReady=modes.map((_mode,n)=>new Promise(resolve=>{entered[n]=resolve;}));
    const spec=defineTool({name:"tool",description:"fixture",parameters:{},output:{schema:{type:"string"},
      render:()=>text("public"), presentationMeta:()=>null},
      execute:async(args,exec)=>{
        if(physical && modes[args.n]!=="unlogged") {
          const visit=live.checks.at(-1);
          assert.equal(visit.args.n,args.n); assert.equal(visit.passed,true);
          const i=starts.get(args.n), row=visit.synced[i];
          assert.equal(row.type,"tool/call"); assert.equal(row.data.arguments,q({n:args.n}));
          assert.ok(!visit.synced.some(e=>e.type==="tool/result" && e.sourceEventSeqs.includes(i)));
          const b='(⟨"shared","tool",'+q(q({n:args.n}))+"⟩ : SlotReferences.Block)";
          coldGuard("callEvent (layout "+i+" "+row.time+' 0 "") '+i+" "+b+" == "+json(row));
          preBodyReads++;
        }
        await new Promise(resolve=>{pending.set(args.n,resolve);entered[args.n]();});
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
      if(event==="tools/execute")return physical?web.checkpoint(e,next):next();
      assert.equal(event,"tools/post-execute");
      return modes[e.arguments.n]==="block"?{kind:"block",feedback:text("policy")}:{kind:"accept"};
    }};
    if(physical) {
      session.append("turn/start",{turn:1});
      session.append("step/start",{turn:1,step:1});
    }
    const append=session.append.bind(session);
    let active;
    function record(n,tag,data,options) {
      if(tag==="tool/result" && modes[n]==="appendFailure")throw Error("fixture before append");
      const event=append(tag,data,options);
      if(tag==="tool/call")starts.set(n,event.seq);
      if(tag==="tool/result")refs.set(n,event);
      return event;
    }
    if(physical)session.append=(tag,data,options)=>record(active,tag,data,options);
    function advertise(n) {
      const call={type:"tool-call",id:"shared",name:"tool",arguments:q({n})};
      session.append("assistant/message",{turn:1,step:1,stream:[],message:{id:"assistant-"+n,
          role:"assistant",source:{kind:"model",provider:"fixture",model:"fixture"},content:[call]}},{surfaceOp:"append"});
    }
    function launch(n) {
      active=n;
      const mode=modes[n];
      const controller=new AbortController();
      if(mode==="skip")controller.abort();
      const agent=physical?live.agent:{session:{append:(tag,data,opts)=>record(n,tag,data,opts)}};
      return execute({agent,signal:controller.signal,calls:[{name:"tool",id:"shared",arguments:q({n})}],
        ...(mode==="unlogged"?{}:{log:{turn:1,step:1}})},slot,()=>1).then(batch=>batch,e=>{
          assert.equal(mode,"appendFailure"); assert.match(String(e),/before append/);return undefined;
        });
    }
    const jobs=physical?[]:modes.map((_mode,n)=>launch(n));
    await tick();
    for(const n of order) {
      if(physical) {
        if(modes[n]!=="unlogged") {
          advertise(n);
          await compareRecovery(await live.flushRead(),"TOOL_NOT_STARTED",live);
        }
        jobs[n]=launch(n);
        if(modes[n]!=="skip") {
          // The real pre-body flush performs asynchronous filesystem IO.
          // Wait for body entry or an early rejected batch.
          await Promise.race([bodyReady[n],jobs[n].then(()=>{if(!pending.has(n))throw Error("expected body entry");})]);
        }
        if(n===order[0])await checkpoint("TOOL_OUTCOME_UNKNOWN");
      }
      session.append("session/title",{title:"unrelated",messageSeqs:[],source:{kind:"user"}});
      if(modes[n]!=="skip") {assert.ok(pending.has(n));pending.get(n)();}
      await tick();
      if(physical){await jobs[n];await checkpoint(modes[n]==="appendFailure"?"TOOL_OUTCOME_UNKNOWN":undefined);}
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
      for(const rows of cuts) {
        const sample=ev && rows[ev.seq];
        if(!sample) {
          if(ev)assert.ok(rows.length<=ev.seq);
          continue;
        }
        assert.equal(sample.type,"tool/result");
        const [i]=sample.sourceEventSeqs;
        assert.equal(i,starts.get(n));
        const start=rows[i];
        assert.ok(i<sample.seq);assert.equal(start.seq,i);
        const layout="(layout "+[i,start.time,sample.time,q(ev.data.message.id)].join(" ")+")";
        const b='(⟨"shared","tool",'+q(q({n}))+"⟩ : SlotReferences.Block)";
        coldGuard("callEvent "+layout+" "+i+" "+b+" == "+json(start));
        coldGuard("resultEvent "+layout+" "+sample.seq+" "+b+" ⟨none,"+record+"⟩ ["+i+"] == "+json(sample));
        pairs++;
      }
      if(mode==="unlogged"||mode==="appendFailure") { assert.equal(ev,undefined);continue; }
      assert.ok(ev);published++;
      const source=starts.get(n);assert.deepEqual(ev.sourceEventSeqs,[source]);assert.ok(source<ev.seq);
      assert.equal(session.snapshotEvents()[source].data.arguments,q({n}));
      const h="(⟨1,1,"+q(ev.data.message.id)+', "shared"⟩ : Header)';
      guard("row "+h+" "+record+" == "+json(ev.data));
    }
    if(physical)physicalRuns+=modes.length;
    batches+=modes.length;
  }
  for(const pair of [["ok","ok"],["ok","error"],["block","ok"],["appendFailure","ok"],["unlogged","ok"],["ok","skip"]])
    for(const order of [[0,1],[1,0]])await run(pair,order);
  // A v4 lifecycle can reuse the public ID after the first result has
  // closed it. Keep the original overlapping in-memory cases above.
  for(const compression of ["none","zstd"])
    for(const modes of [["ok","error"],["block","ok"],["ok","skip"],["ok","unlogged"],["ok","appendFailure"]])
      await run(modes,[0,1],compression);
  fs.writeFileSync(path.join(out,"ResultJournalObservations.lean"),lines.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"ResumeStabilityObservations.lean"),resumed.join("\n")+"\n");
  console.log("DSH cold resume:",resumeCount,"copied files, two complete resumes each");
  fs.writeFileSync(path.join(out,"RecoveryClaimObservations.lean"),recovery.join("\n")+"\n");
  console.log("DSH cold recovery claims",classifications);
  fs.writeFileSync(path.join(out,"ResultReadbackObservations.lean"),cold.join("\n")+"\n");
  console.log("DSH physical journal:",physicalRuns,"batches,",preBodyReads,"logged pre-body reads,",reopens,"flush/reopens,",pairs,"linked pairs,",coldChecks,"Lean observations");
  console.log("DSH result journal:",batches,"batches,",deliveriesSeen,"observer deliveries,",published,"result rows,",checks,"Lean observations");
};
