// Read the parent relation through the original bind closure and key walker.
// Recording WeakMap writes distinguishes an accepted rebind to the same parent
// from a refusal that leaves exactly the same graph.
const [compiler,root,out]=process.argv.slice(2);
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
const {oracle}=require("./oracle.cjs");
const toolsTree=file("core/tools/src/index.ts");
const Tools=methods(toolsTree,["view","executable"],{});
const Layer=methods(toolsTree,["admits"],{});
const tree=file("core/scope/src/index.ts");
const defs=[
  "open HarnessSecurity.ScopeLineage",
  "def chainIds (s : State) (fuel k : Nat) := ((walk s.parents fuel (some k)).getD []).toArray",
  "def access (s : State) (h : Nat) := ((s.handles h).map (fun k=>#[k])).getD #[]",
  "def writeIds (s : State) (fuel : Nat) (c : Change) : Array Nat := Id.run do",
  "  let some (key,p) := requested s c | return #[]",
  "  let some path := walk s.parents fuel (some p) | return #[]",
  "  return if path.contains key then #[] else #[key,p]",
];
defs.push(
  "def traceEdits : List ScopedRegistration.Edit := [(.install ⟨0,\"tool\",⟨10,false⟩,{}⟩),(.install ⟨3,\"tool\",⟨13,false⟩,{}⟩),(.install ⟨5,\"tool\",⟨15,true⟩,{}⟩)]",
  "def traceScope (id : Nat) : Option Nat := if id = 0 then none else some id",
  "def traceFilter : Nat → Option (List ToolScope.Filter) | 2 => some [⟨none,some [\"tool\"]⟩] | 3 | 5 => some [] | _ => none",
  "def execId (s : State) (n k : Nat) := Id.run do",
  "  let some path := walk s.parents n (s.parents k) | return #[]",
  "  let visible := ScopedRegistration.lookup traceScope traceEdits (layersOf path traceFilter) k ((traceFilter k).getD []) \"tool\"",
  "  return ((ToolScope.executable visible).map (fun v=>#[v.definition])).getD #[]",
);
const audit=oracle(out,"ScopeLineageObservations","ScopeLineage",defs);
const B=(key,parent)=>["bind",key,parent], R=(h,parent)=>["rebind",h,parent];
const histories=[
  [B(1,2),B(2,3),B(3,4),B(1,5),R(0,3),R(2,1),R(3,5),R(0,3),R(1,5),B(4,4),B(4,5)],
  [R(0,2),B(1,1),B(1,2),R(2,1),B(2,3),B(3,1),R(2,4),B(3,1),R(4,1),R(2,2)],
  [B(1,2),B(2,3),B(3,4),B(4,5),B(5,6),R(4,1),R(2,6),R(4,1),R(0,5)],
];
function compare(ops,n) {
  const writes=[];
  class RecordedParents extends WeakMap {
    set(key,parent){writes.push(key.id,parent.id);return super.set(key,parent);}
  }
  const names=["linkScopeParent","bindScopeParent","scopeParentOf","scopeChainOf"];
  const src=load(declarations(tree,names),"({"+names.join(",")+"})",{scopeParents:new RecordedParents()});
  const keys=Array.from({length:7},(_,id)=>({id})),handles=new Map();
  const Layers=methods(file("core/scope/src/store.ts"),["peek","chainLayers"],{scopeChainOf:src.scopeChainOf});
  function layer(id,conditional=false,deny=false) {
    return Object.assign(new Layer(),{tools:new Map(id===undefined?[]:[["tool",{definition:{id},when:conditional?()=>true:undefined}]]),
      restrictions:deny?[{deny:new Set(["tool"])}]:[]});
  }
  const layers=Object.assign(new Layers(),{global:layer(10),scoped:new Map([[keys[2],layer(undefined,false,true)],[keys[3],layer(13)],[keys[5],layer(15,true)]])});
  const tools=Object.assign(new Tools(),{layers});
  const fuel=keys.length;
  const history=[];
  let state="ScopeLineage.empty";
  for(const [i,[op,id,p]] of ops.entries()){
    writes.length=0;
    const term="(."+op+" "+id+" "+p+")";
    try {
      if(op==="bind")handles.set(i,{binding:src.bindScopeParent(keys[id],keys[p]),key:id});
      else handles.get(id)?.binding.rebind(keys[p]);
    }catch(err){if(!(err instanceof Error) || !/^dsh-scope:/.test(err.message))throw err;}
    audit.observe("writeIds "+state+" "+fuel+" "+term,[...writes]);
    const next="scopeState"+n+"_"+i;
    defs.push("def "+next+" := change "+fuel+" "+i+" "+state+" "+term);
    history.push(term);
    for(const k of keys.slice(1)){
      audit.observe("chainIds "+next+" "+fuel+" "+k.id,src.scopeChainOf(k).map(o=>o.id));
      const body=tools.executable("tool",k);
      audit.observe("execId "+next+" "+fuel+" "+k.id,body?[body.id]:[]);
      const parent=src.scopeParentOf(k);
      audit.observe("(("+next+".parents "+k.id+").map (fun x=>#[x])).getD #[]",parent?[parent.id]:[]);
    }
    for(const h of [0,i,id]){
      const ref=handles.get(h);
      audit.observe("access "+next+" "+h,ref?[ref.key]:[]);
    }
    state=next;
  }
  audit.observe("covers "+fuel+" 0 ScopeLineage.empty ["+history.join(",")+"]",true);
}
histories.forEach(compare);
console.log("Scope binding and ancestry observations: "+audit.write());
