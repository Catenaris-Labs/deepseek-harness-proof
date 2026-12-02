// Compare full resolver outputs, including absence and the ordered resource
// list, with the compiled translation of gateway/src/access.ts.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle} = require("./oracle.cjs");
const tree = file("api/gateway/src/access.ts");
const {callResources,eventResources} = load(declarations(tree,[
  "GLOBAL","read","collect","lookupResources","defaultFieldId","callResources","eventResources"
]),"({callResources,eventResources})");
const log = oracle(out,"ResolutionObservations","ResourceResolution");
const threw = Symbol("resolver threw");
const json = value=>"(Lean.Json.parse "+literal(JSON.stringify(value))+").toOption.getD Lean.Json.null";
const answer = value=>value === threw ? ".threw" : value === undefined ? ".absent" : "(.value ("+json(value)+"))";
const option = value=>value === undefined ? "none" : "(some "+literal(value)+")";
const list = items=>"["+items.join(",")+"]";
function read(value) {
  if (value === threw) throw Error("fixture reader");
  return value;
}
function observe(term,result) {
  const wire = result && result.map(r=>r.id === undefined ? [r.kind] : [r.kind,r.id]);
  log.observe("("+term+" |>.toList.map (fun rs => (rs.map (fun r => (r.kind :: r.id.toList).toArray)).toArray)).toArray",
    wire ? [wire] : []);
}
function compare({defaults=[], params=[], context, readers=[], args={}, cancellation}) {
  const kinds = defaults.map(d=>d.field ? {kind:d.kind,field:d.field} : {kind:d.kind,resolve:({args:seen,parameters})=>{
    assert.equal(seen,args);
    assert.deepEqual(parameters.map(p=>p.wire),params.map(p=>p.wire));
    return read(d.result);
  }});
  const typert = {
    resources:{entries:()=>kinds},
    contexts:{getHost:()=>({resource:context?.kind})},
    lookups:{get:key=>({resource:key})}
  };
  const descriptor = {invocation:context ? {kind:"context",wire:context.wire,context:"ctx"} : {kind:"service"},
    parameters:params.map(p=>({wire:p.wire,lookup:p.lookup})),cancellation};
  const signal = new AbortController().signal;
  const callbacks=Object.fromEntries(readers.map(([k,v])=>[k,(...values)=>{
    assert.deepEqual(values,[...params.map(p=>args[p.wire]),...cancellation === undefined ? [] : [signal]]);
    return read(v);
  }]));
  const source=callResources(typert,callbacks,descriptor,args,signal);
  const declarations=list(defaults.map(d=>"("+literal(d.kind)+","+(d.field ? ".field "+literal(d.field) :
    ".resolver "+answer(d.result))+")"));
  const ctx=context ? "(some ("+literal(context.kind)+","+literal(context.wire)+"))" : "none";
  const parameters=list(params.map(p=>"⟨"+literal(p.wire)+","+option(p.lookup)+"⟩"));
  const readerTerm=list(readers.map(([k,v])=>"("+literal(k)+","+answer(v)+")"));
  const plan="(⟨"+[declarations,ctx,parameters,readerTerm].join(",")+"⟩ : HarnessSecurity.Resolution.Plan)";
  const fields=Object.entries(args).filter(([,v])=>v !== undefined).map(([k,v])=>
    "if k = "+literal(k)+" then some ("+json(v)+") else ").join("");
  observe("HarnessSecurity.Resolution.endpointResources "+plan+" (fun k => "+fields+"none)",source);
}
for (const value of [undefined,null,"","x",[],["x"],["x","x","y"],[null],true,0,{},threw]) {
  compare({defaults:[{kind:"session",result:value}]});
  compare({readers:[["session",value]],params:[{wire:"wire"}],args:{wire:"arg"},cancellation:1});
  const callback={session:()=>read(value)};
  observe('HarnessSecurity.Resolution.notificationResources [("session",'+answer(value)+')]',eventResources(callback,[]));
}
observe("HarnessSecurity.Resolution.notificationResources []",eventResources(undefined,[]));
for (const args of [{},{v:{value:"x"}},{v:null,b:{value:"y"}},{v:{},b:{value:"ignored"}},
  {v:[],b:{value:"z"}},{value:"top",v:{value:"nested"}},{value:null,v:{value:"nested"}}]) {
  for (const named of [false,true]) {
    compare({defaults:[{kind:"session",field:"value"}],params:[{wire:"v"},{wire:"b"},...(named ? [{wire:"value"}] : [])],args});
  }
}
for (const context of [undefined,{kind:"session",wire:"root"}]) for (const args of [
  {},{root:"p",x:"a",y:"b"},{x:null,y:"b"},{root:"p",x:"",y:"b"}
]) for(const readers of [[],[["session","winner"]],[["session",threw]]]) {
  compare({defaults:[{kind:"project",result:"p"},{kind:"session",result:threw}],
    params:[{wire:"x",lookup:"session"},{wire:"y",lookup:"session"}],context,readers,args});
}
compare({defaults:[{kind:"a",result:"first"},{kind:"b",result:"second"}],readers:[["b","override"],["c","last"]]});
console.log("Recorded "+log.write()+" resource-resolution observations for Lean.");
