// Run the guarded Host plugin start, both tools lookups and the Cordis-scoped
// registry. The group test double supplies the context and awaits plugin apply.
const assert=require("node:assert/strict");
const {oracle,literal}=require("./oracle.cjs");

module.exports=async function compare({out,moduleFrom,from,file,methods,trace,rawService,contexts,services,keys,layers,scoped,Context,toolSchema}){
  const names=["sandboxDefineTool","sandboxRegisterTool","guardedPlugin"];
  const guard=moduleFrom("extensions/cordis-host-runner/src/guard.ts",names,
    {Context,HarnessError:Error,...toolSchema,scopeOf:scoped.scopeOf});
  const {startHostHalf}=from(file("extensions/cordis-host-runner/src/lifecycle.ts"),["startHostHalf"],guard);
  const defs=["open DynamicTools ScopedRegistration",
    "private def origin : Nat → Option Nat | 0 => none | 1 | 2 => some 11 | 3 => some 12 | 4 => some 13 | _ => some 14",
    "private def j (s : String) := (Lean.Json.parse s).toOption",
    "private def viewRow (s : Schema) := #[s.name,s.description,s.parameters.compress,toString s.deferred]"];
  const check=oracle(out,"DynamicToolsObservations","DynamicTools",defs);
  const registryTerms=[],handles=new Map(),ids=new WeakMap(),definitions=new Map();
  const allScopes=[undefined,11,12,13,14];
  const scope=n=>n===undefined?"none":"(some "+n+")";
  const facades=[];
  for(const [i,ctx] of contexts.entries()){
    // Host the runner under this use-site context. Each fixture child fiber
    // supplies its context through the original vendored Context.extend.
    const owner=ctx.extend({});
    owner.plugin=()=>{
      const groupCtx=owner.extend({});
      groupCtx.plugin=plugin=>{
        const pluginCtx=groupCtx.extend({fiber:{inject:i%2?{tools:null}:{}}});
        pluginCtx.tools=trace.getTraceable(pluginCtx,rawService);
        pluginCtx.get=name=>name==="tools"?pluginCtx.tools:undefined;
        return {await:()=>plugin.apply(pluginCtx),dispose:async()=>{}};
      };
      return {await:async()=>{},ctx:groupCtx};
    };
    const Group=methods(file("extensions/cordis-host-runner/src/index.ts"),["requireGroup"],{});
    const runner=Object.assign(new Group(),{rootCtx:owner});
    const group=runner.requireGroup();
    assert.equal(runner.requireGroup(),group);
    const run=f=>{facades.push(f);};
    await startHostHalf(group,i%2?{name:"fixture",apply:run}:run,e=>{throw e;});
    assert.equal(facades[i].tools,facades[i].get("tools"));
    for(const verb of ["register","schemas","get","setExecutor","execute","guard"]){
      const own=Object.keys(facades[i].tools).indexOf(verb)+1;
      check.observe("Pure.dtOwnVerb "+literal(verb),own);
    }
  }
  const q=literal;
  const raw=(name,id)=>({name,description:"definition "+id,parameters:{value:{type:"string",description:"input"}},output:{schema:{type:"string"},render:()=>[]},execute:async()=>"fixture"});
  function definition(name,id,marked){
    const k=[name,id,marked].join("/");
    if(!definitions.has(k)){
      const d=marked?guard.sandboxDefineTool(raw(name,id)):raw(name,id);
      ids.set(d,id);definitions.set(k,d);
    }
    return definitions.get(k);
  }
  function snapshot(){
    const prefix="dynOps"+registryTerms.length;
    defs.push("private def "+prefix+" : List Action := ["+registryTerms.join(",")+"]");
    for(const n of allScopes)for(const name of ["alpha","beta","run_code"]){
      const layer=n===undefined?layers.global:layers.peek(keys.get(n));
      const v=layer?.tools.get(name);
      const term="(history origin "+scope(n)+" "+q(name)+" 0 none "+prefix+").map (fun s => #[s.token,s.call.entry.definition,if s.call.entry.conditional then 1 else 0])";
      check.observe("("+term+").getD #[]",v?[handles.get(v).token,ids.get(v.definition),v.when===undefined?0:1]:[]);
    }
  }
  function add(i,name,id,marked=true,via="property"){
    const api=via==="lookup"?facades[i].get("tools"):facades[i].tools;
    const token=registryTerms.length,d=definition(name,id,marked);
    const current=scoped.scopeOf(contexts[i]);
    let dispose;
    try{
      // Extra options and scope arguments are not forwarded by the facade.
      const extra={when:()=>false};
      dispose=via==="helper"?guard.sandboxRegisterTool(facades[i],d):api.register(d,extra,keys.get(14));
    }catch(e){assert.match(e.message,/dynamic tool registration|already registered|reserved/);}
    if(dispose){
      const layer=current===undefined?layers.global:layers.peek(current);
      const registered=layer.tools.get(name);
      assert.equal(registered.definition,d);
      const h={token,dispose};handles.set(registered,h);handles.set(token,h);
    }
    registryTerms.push("(.call ⟨"+i+',"register",true,'+marked+","+q(name)+","+id+",{}⟩)");
    snapshot();
  }
  function undo(token){
    handles.get(token).dispose();
    registryTerms.push("(.dispose "+token+")");snapshot();
  }
  function read(ctxId,name){
    const api=facades[ctxId].get("tools"),k=scoped.scopeOf(contexts[ctxId]);
    const input=services[ctxId].definitions(k);
    const rows="dynDefs"+registryTerms.length;
    // Scope objects have identity only. Recover their labels from the fixture Map.
    const label=scope([...keys].find(([,identity])=>identity===k)?.[0]);
    const ds=input.map(d=>"⟨"+q(d.name)+","+q(d.description)+", j "+q(JSON.stringify(d.parameters))+", "+(d.deferLoading===true)+","+ids.get(d)+"⟩");
    defs.push("private def "+rows+" (k : Option Nat) : List Definition := if k = "+label+" then ["+ds.join(",")+"] else []");
    const all=api.schemas(keys.get(14)),hit=api.get(name,keys.get(14));
    function canonical(v){
      if(Array.isArray(v))return v.map(canonical);
      return v!==null && typeof v==="object" ? Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])) : v;
    }
    function show(row){
      assert.deepEqual(Object.keys(row).sort(),["name","description","parameters",...(row.deferLoading===true?["deferLoading"]:[])].sort());
      return [row.name,row.description,JSON.stringify(canonical(row.parameters)),String(row.deferLoading===true)];
    }
    const args=" origin "+rows+" "+ctxId;
    check.observe("(((schemas"+args+").getD []).map viewRow).toArray",all.map(show));
    check.observe("(((lookup"+args+" "+q(name)+").join).map viewRow).toList.toArray",hit?[show(hit)]:[]);
    if(hit){hit.parameters.extra="fixture";assert.equal(api.get(name).parameters.extra,undefined);}
    registryTerms.push('(.call ⟨'+ctxId+',"get",true,false,'+q(name)+',0,{}⟩)');snapshot();
  }
  add(0,"alpha",1);add(1,"alpha",2,true,"lookup");add(2,"alpha",3);add(3,"alpha",4,false);
  add(3,"beta",5,true,"helper");add(1,"run_code",6);
  read(1,"alpha");read(0,"beta");read(3,"beta");
  undo(1);add(2,"alpha",7,true,"helper");undo(1);read(1,"alpha");read(2,"beta");
  undo(10);undo(4);undo(0);
  const Runner=methods(file("extensions/cordis-host-runner/src/index.ts"),["run","resolvePlan","owned","createAttempt","runResponse"],
    {brandString:s=>s,missingPluginMessage:id=>"missing "+id});
  await require("./dynamic-run-compare.cjs")(Runner,defs,check);
  console.log("Dynamic Host tools:",check.write(),"boundary observations");
};
