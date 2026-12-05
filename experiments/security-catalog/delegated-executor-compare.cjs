// Exercise preset inheritance and public executor dispatch against the same
// scope-parent WeakMap. Provider identities are observed on the original input.
const assert = require("node:assert/strict");

module.exports = async function compare(compiler,root,defs,check,provider,probe) {
  const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
  const scopes=file("core/scope/src/index.ts"), tag=Symbol("fixture scope");
  const names=["scopeOf","linkScopeParent","bindScopeParent","scopeParentOf","scopeChainOf"];
  const api=load(declarations(scopes,names),"({"+names.join(",")+"})",{scopeParents:new WeakMap(),kScope:tag});
  const Presets=methods(file("preset/agent-preset-registry/src/index.ts"),
    ["generationFor","join","composeFrom","bind","collect"],api);
  const invalid=load(declarations(file("core/tools/src/executor.ts"),["duplicateToolCallError"]),
    "duplicateToolCallError",{LlmError:Error});
  class Unavailable extends Error {}
  const Tools=methods(file("core/tools/src/index.ts"),["setExecutor","selectExecutor","execute"],
    {...api,duplicateToolCallError:invalid,ToolExecutorUnavailableError:Unavailable});
  const presets=Object.assign(new Presets(),{bindings:new WeakMap(),generations:new Map()});
  const tools=Object.assign(new Tools(),{scoped:new WeakMap()});
  const keys=Array.from({length:12},(_,id)=>({id}));
  const ctx=k=>({[tag]:keys[k],get:()=>undefined,systemPrompt:{getSectionOrder:()=>0,section:()=>()=>{}},effect(fn){
    const setup=fn();
    if(typeof setup==="function")return setup;
    const cleanup=[...setup];return ()=>cleanup.toReversed().forEach(f=>f());
  }});
  // Two live revisions can share a public preset name.
  const revision=n=>({key:keys[n],users:0,retired:false,mount:{presetId:"shared"}});
  const old=revision(7),newer=revision(8);
  for(const gen of [old,newer])presets.generations.set(gen.key,gen);
  let state="ScopeLineage.empty",reg="ExecutorEntry.empty",index=0,time=0,requests=0,attempts=0,entered=0;
  const remember=expr=>{
    const next="delegatedScope"+index++;
    defs.push("private def "+next+" := "+expr);state=next;
  };
  function edge(k,p){remember("ScopeLineage.change 20 "+index+" "+state+" (.bind "+k+" "+p+")");}
  api.bindScopeParent(keys[7],keys[9]);edge(7,9);
  api.bindScopeParent(keys[8],keys[9]);edge(8,9);
  const parent=ctx(1);
  presets.join(parent,keys[1],old);edge(1,7);
  function join(k,parentKey,scoped=true) {
    const child=ctx(scoped?k:undefined),caller=ctx(parentKey);
    const registered=scoped && presets.bindings.has(keys[k]);
    const expr="ScopeLineage.composeChild "+state+" 20 "+index+" "+parentKey+" "+k+
      " (fun g => g == 7 || g == 8) "+registered+" "+scoped;
    let result;
    try {result=presets.composeFrom(child,caller);}
    catch(e){assert.match(e.message,/already joined|requires a scope|scope parent link|scope key is already bound/);}
    attempts++;
    check.observe("("+expr+").isSome",result==="shared");
    if(result!==undefined)assert.equal(result,"shared");
    remember("("+expr+").getD "+state);
    // No mutation on refused joins, including an existing bare scope edge.
    for(const id of [1,k,7,8]){
      check.observe("((ScopeLineage.walk "+state+".parents 20 (some "+id+")).getD []).toArray",api.scopeChainOf(keys[id]).map(v=>v.id));
    }
  }
  const disposers=[];
  function install(k,kind){
    const id=time,scope=k===undefined?"none":"(some "+k+")";
    tools.ctx=ctx(k);
    const value=provider(kind,id,tools.ctx);
    try{disposers[id]={fn:tools.setExecutor(value),scope};}
    catch(e){assert.match(e.message,/Only one tool executor/);}
    const next="delegatedReg"+time++;
    defs.push("private def "+next+" := ExecutorEntry.step "+reg+" "+id+" (.install "+scope+" ⟨."+kind+","+id+"⟩)");
    reg=next;return id;
  }
  function dispose(id){
    const {fn,scope}=disposers[id];fn();
    const next="delegatedReg"+time;
    defs.push("private def "+next+" := ExecutorEntry.step "+reg+" "+time+" (.dispose "+scope+" "+id+")");
    reg=next;time++;
  }
  async function dispatch(ids) {
    for(const k of ids){
      for(const [id,name,gate] of [["s","run_code","allow"],["s","ordinary","allow"],
          ["s","run_code","deny"],["denyOnce","run_code","ask"],["yes","run_code","ask"]]){
        const input={agent:keys[k],signal:new AbortController().signal,calls:[{id,name,arguments:'{"i":0}'}]};
        const result=await probe(tools,input,gate,Unavailable);
        const where=reg+" "+state+" 20 "+k;
        check.observe("ids (ScopeLineage.providerAt "+where+")",result.selected);
        const args=' [⟨'+JSON.stringify(id)+','+JSON.stringify(name)+'⟩] 0 '+JSON.stringify(gate)+
          ' (q true '+JSON.stringify(id==="denyOnce"?"rejected":"allowed-once")+') (stages false)';
        check.observe("ids (ScopeLineage.childBody "+where+args+")",result.body);
        entered+=result.body.length;
        requests++;
      }
    }
  }
  join(2,1);join(6,1);join(2,1);join(10,1,false);join(10,11);
  api.bindScopeParent(keys[5],keys[9]);edge(5,9);join(5,1);
  join(7,1);join(9,1);join(10,5);
  await dispatch([1,2]);
  install(undefined,"native");await dispatch([1,2]);
  install(9,"native");const oldProvider=install(7,"ptc");await dispatch([1,2]);
  const own=install(1,"native");await dispatch([1,2]);
  dispose(own);await dispatch([1,2]);install(1,"ptc");dispose(own);
  const childOwn=install(2,"native");install(2,"ptc");await dispatch([1,2]);
  dispose(childOwn);await dispatch([1,2]);
  await dispatch([6]);
  await presets.bind(parent,newer);
  // The binding handle for Agent 1 was allocated at the third edge above.
  remember("ScopeLineage.change 20 "+index+" "+state+" (.rebind 2 8)");
  join(3,1);
  join(4,3);
  install(8,"ptc");await dispatch([1,2,3,4,6,7,8]);
  dispose(oldProvider);await dispatch([1,2,3,4,6,7,8]);
  console.log("Inherited preset executor routing:",attempts,"composeFrom calls,",requests,"public dispatches,",entered,"tool body entries");
};
