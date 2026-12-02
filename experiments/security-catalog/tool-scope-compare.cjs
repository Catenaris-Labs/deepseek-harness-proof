const [compiler,dsh,out]=process.argv.slice(2);
const {literal,oracle}=require("./oracle.cjs");
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const check=oracle(out,"ToolScopeObservations","ToolScope");
const tree=file("core/tools/src/index.ts");
const Tools=methods(tree,["view","executable"],{}),Layer=methods(tree,["admits"],{});
const keys=file("core/scope/src/index.ts");
const parents=new WeakMap();
const scopeChainOf=load(declarations(keys,["scopeChainOf"]),"scopeChainOf",{scopeParents:parents});
const Layers=methods(file("core/scope/src/store.ts"),["peek","chainLayers"],{scopeChainOf});
const key="tool";
const noFilter=[null,null],deny=[null,[key]],allow=[[key],null],empty=[[],null];
const optionList=xs=>xs===null?"none":"(some ["+xs.map(literal).join(",")+"])";
function layer(label,conditional,filters) {
  const obj=new Layer();
  obj.tools=new Map(label===null?[]:[[key,{definition:label,...(conditional?{when:()=>true}:{})}]]);
  obj.restrictions=filters.map(([a,d])=>({allow:a===null?undefined:new Set(a),deny:d===null?undefined:new Set(d)}));
  const reg=label===null?"none":"(some ⟨"+literal(label)+","+conditional+"⟩)";
  return {obj,reg,term:"⟨"+reg+",["+filters.map(([a,d])=>"⟨"+optionList(a)+","+optionList(d)+"⟩").join(",")+"]⟩"};
}
const {bindScopeParent,scopeParentOf}=load(declarations(keys,["linkScopeParent","bindScopeParent","scopeParentOf"]),
  "({bindScopeParent,scopeParentOf})",{scopeParents:parents});
const Presets=methods(file("preset/agent-preset-registry/src/index.ts"),["generationFor","composeFrom","join"],
  {scopeOf:ctx=>ctx.key,scopeParentOf,bindScopeParent});
function compare(global,elder,parent,child,shared=false) {
  const registry=new Tools();
  const ls=new Layers();
  ls.global=global.obj; ls.scoped=new WeakMap(); registry.layers=ls;
  const g={},p={},c={}; bindScopeParent(p,g);
  if(shared){
    const revision={key:g,mount:{presetId:"stock"},users:1};
    const presets=new Presets();
    presets.generations=new Map([[g,revision]]);presets.bindings=new Map();
    presets.composeFrom({key:c,effect(){}},{key:p});
    require("node:assert/strict").equal(scopeParentOf(c),g);
  } else bindScopeParent(c,p);
  for(const [scope,l] of [[g,elder],[p,parent],[c,child]]) if(l)ls.scoped.set(scope,l.obj);
  const none="(ToolScope.emptyLayer : ToolScope.Layer String)";
  const inherited=(shared?[elder]:[elder,parent]).filter(Boolean).map(l=>l.term);
  for(const [scope,as,own] of [[p,elder?[elder.term]:[],parent],[c,inherited,child]]) {
    const term="(ToolScope.visible "+literal(key)+" ("+global.reg+" : Option (ToolScope.Registration String)) ["+
      as.join(",")+"] "+(own?own.term:none)+")";
    check.observe('('+term+'.map (·.definition) |>.getD "")',registry.view(scope).visible.get(key)??"");
    check.observe('(ToolScope.executable '+term+' |>.getD "")',registry.executable(key,scope)??"");
  }
}
for (const global of [layer("global",false,[]),layer("global",true,[]),layer(null,false,[])]) {
  for(const elder of [null,layer("ancestor",false,[allow])])
    for(const parent of [null,layer(null,false,[allow]),layer("parent",false,[deny]),layer("parent",true,[noFilter])])
      for(const child of [null,layer(null,false,[deny]),layer(null,false,[allow,empty]),layer("child",false,[deny]),layer("child",true,[])])
        compare(global,elder,parent,child);
}
for(const parent of [null,layer("parent",false,[deny]),layer(null,false,[allow])])
  for(const child of [null,layer(null,false,[deny]),layer("child",true,[])])
    compare(layer("global",false,[]),layer("generation",false,[allow]),parent,child,true);
console.log("Recorded "+check.write()+" scope and direct execution lookups for Lean.");
