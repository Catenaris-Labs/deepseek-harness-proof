// Drive a freshly hydrated session through request, the scoped guard scan and
// native dispatch. The only tool effect is incrementing a local counter.
module.exports = function restoredDispatch(compiler, dsh, Service, approval) {
  const assert = require("node:assert/strict");
  const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const {bus,filter} = require("./waterfall-fixture.cjs")(compiler,dsh);
  const {literal} = require("./oracle.cjs");
  const store = file("core/scope/src/store.ts");
  const Entries = load(only(store,n=>ts.isClassDeclaration(n) && n.name?.text==="AnonymousEntries").getText(),"AnonymousEntries");
  const parents = new WeakMap();
  const scopeChainOf = load(declarations(file("core/scope/src/index.ts"),["scopeChainOf"]),"scopeChainOf",{scopeParents:parents});
  const scopeTarget = load(declarations(file("core/scope/src/index.ts"),["scopeTarget"]),"scopeTarget",
    {CordisContext:{filter},scopeOf:()=>undefined,scopeParents:parents,carrierKeys:new WeakMap()});
  const {Slot} = require("./native-approval-fixture.cjs")(compiler,dsh,scopeTarget);
  const Layers = methods(store,["chainLayers"],{scopeChainOf});
  const Tools = methods(file("core/tools/src/index.ts"),["checkGuards"]);
  const structured = file("subagent/subagent/src/structured.ts");
  const attach = load(declarations(structured,["STRUCTURED_OUTPUT_TOOL","STRUCTURED_OUTPUT_INSTRUCTION","attachStructuredRuntime"]),
    "attachStructuredRuntime",{validateJsonSchemaValue:()=>[]});

  return async function compare(audit,term,reopen) {
    for (const mode of ["open","staged","captured","pending","outer-failed","direct","parent","removed",
                        "throw","policy-never","audit-failure","suppressed","cancelled","missing"]) {
      const session = reopen();
      const root = {}, agent = {session}, sibling = {};
      parents.set(agent,root);
      parents.set(sibling,root);
      const layer = () => ({guards:new Entries()});
      const [global,ancestor,leaf,other] = Array.from({length:4},layer);
      const tools = new Tools();
      tools.guards = Object.assign(new Layers(),{global,scoped:new Map([[root,ancestor],[agent,leaf],[sibling,other]])});
      const visited = [];
      global.guards.append(()=>{visited.push("global");});
      ancestor.guards.append(()=>{visited.push("parent");});
      other.guards.append(()=>{throw Error("sibling guard was visible");});
      let definition, finish;
      attach({tools:{
        register:d=>{definition=d;},
        guard:g=>leaf.guards.append(exec=>{visited.push("child");return g(exec);})
      },systemPrompt:{section(){},getSectionOrder(){return 0;}},on:(_,callback)=>{finish=callback;}},
      {type:"object"},()=>true);
      async function setState() {
        if (["parent","removed","throw"].includes(mode)) {
          const undo = ancestor.guards.append(()=>{
            visited.push("late");
            if (mode==="throw") throw Error("guard failed");
            return {reason:"parent refused",info:{layer:"parent"}};
          });
          if (mode==="removed") undo();
        }
        if (!["staged","captured","pending","outer-failed","direct"].includes(mode)) return;
        const token = {};
        const inner = {name:"structured_output",concludeTurn(){},
          parent:["pending","outer-failed"].includes(mode) ? token : undefined};
        await definition.execute({},inner);
        if (mode!=="staged") finish(inner,{isError:false});
        if (mode==="outer-failed") finish({name:"run_code",token},{isError:true});
      }
      const gate = mode==="direct" ? "allow" : "ask";
      const policy = mode==="policy-never" ? "never" : "ask";
      const append = session.append.bind(session);
      session.append=(tag,data)=>{
        if (tag==="approval/decided" && mode==="audit-failure") throw Error("audit append failed");
        const row=append(tag,data);
        if (tag==="approval/asked") append("approval/policy",{policy});
        return row;
      };
      const api=Object.assign(new Service(),{config:{},approvalProjectionHandle:approval,
        ctx:{waterfall:async()=>{await setState();return "allowed-once";}}});
      if (gate==="allow") await setState();
      const controller=new AbortController();
      const exec={name:"read",callId:"slot",arguments:{},agent,signal:controller.signal};
      let entries=0;
      const events=bus();
      events.on("tools/pre-execute",()=>({kind:gate}),{global:true});
      events.on("tools/execute",(_exec,next)=>mode==="suppressed" ? {content:[]} : next(),{global:true});
      events.get=()=>api;
      const slot=Object.assign(new Slot(),{ctx:events,tools,
        cancellationStates:new WeakMap([[exec,{callerSignal:exec.signal,bodyInvoked:false}]]),
        deferredContexts:new WeakMap([[exec,[]]]),createExecution:()=>({kind:"ready",exec}),
        resolveExecution:()=>mode==="missing" ? undefined : {execute:async()=>{entries++;return {content:[]};}},
        materializeFinalResult:v=>v,createSuccessResult:(_e,_t,v)=>v,normalizeDispatchResult:(_e,v)=>v});
      const prepared=await slot.prepare(exec);
      const noGuards=["policy-never","audit-failure"].includes(mode);
      const stopsAtParent=["throw","parent"].includes(mode);
      assert.deepEqual(visited,noGuards ? [] : ["global","parent",stopsAtParent ? "late" : "child"],mode);
      if (mode==="parent") assert.deepEqual(prepared.result.error,{message:"parent refused",info:{layer:"parent"}});
      if (mode==="cancelled") controller.abort();
      if (prepared.kind==="dispatch") await slot.dispatch(exec);
      const shouldEnter=["open","staged","outer-failed","removed"].includes(mode);
      assert.equal(entries,Number(shouldEnter),mode);
      const late=mode==="parent" ? ',.denial "parent refused" (some (.mkObj [("layer",.str "parent")]))' :
        mode==="throw" ? ",.raised" : "";
      const captured=["captured","direct"].includes(mode);
      const guards='(RestoredDispatch.ordered [.pass] [2,1] (fun k => if k = 1 then [.pass'+late+
        '] else [RestoredDispatch.childGuard "read" '+captured+' '+(mode==="pending")+']))';
      audit.observe("restoredBodies "+term+" "+literal(gate)+" "+literal(policy)+" "+(mode!=="audit-failure")+" "+
        guards+" "+(mode==="suppressed")+" "+(mode==="cancelled")+" "+(mode!=="missing"),entries);
    }
  };
};
