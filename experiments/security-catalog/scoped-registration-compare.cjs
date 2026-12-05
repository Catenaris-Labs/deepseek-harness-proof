// Execute the fixed DSH registration/lookup methods with the vendored Cordis
// sync effect runner. Scope keys and definition IDs are fixture object identities.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {ts, parse, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, load, methods, declarations} = require("./source-fixture.cjs")(compiler,root);
const {literal, oracle} = require("./oracle.cjs");
const store = file("core/scope/src/store.ts");
const scopes = file("core/scope/src/index.ts");
const tool = file("core/tools/src/index.ts");
const vendor = name => parse(fs.readFileSync(path.join(root,"vendor/cordis/src",name+".ts"),"utf8"));
const classFrom = (tree,name,env={}) => load(only(tree,n => ts.isClassDeclaration(n) && n.name.text === name).getText(),name,env);
const from = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
function moduleFrom(src,names,env={}) {
  const code = file(src).statements.filter(n=>!ts.isImportDeclaration(n) && !ts.isExportDeclaration(n)).map(n=>n.getText()).join("\n");
  return load(code,"({"+names.join(",")+"})",env);
}
const values = moduleFrom("util/values/src/index.ts",["assertNever","isJsonValue","snapshotJsonValue"]);
const schema = moduleFrom("core/tools/src/json-schema.ts",["assertSupportedJsonSchema","isJsonSchemaRecord","isPlainJsonArray","JsonSchemaError","validateJsonSchemaValue"],{
  ...values,HarnessError:classFrom(file("util/error/src/index.ts"),"HarnessError")});
const {kScope} = from(scopes,["kScope"]);
const scoped = from(scopes,["scopeOf","scopeChainOf","scopeParentOf","linkScopeParent","bindScopeParent"],{kScope,scopeParents:new WeakMap()});
const Presets = methods(file("preset/agent-preset-registry/src/index.ts"),["retain","mount","bind","composeFrom","generationFor","collect","join"],{...scoped,RemoteError:Error});
const Layers = classFrom(store,"ScopedLayers",scoped);
const Layer = classFrom(tool,"ToolLayer",{NamedEntries:classFrom(store,"NamedEntries"),AnonymousEntries:classFrom(store,"AnonymousEntries")});
const toolSchema=moduleFrom("core/tools/src/schema.ts",["defineTool","projectToolSchema"],{...values,...schema,HarnessError:Error});
const Tools = methods(tool,["register","view","executable","resolve","schemas","definitions"],{...toolSchema,
  ...from(file("core/tools/src/contracts.ts"),["RUN_CODE_NAME"]),...schema,ToolActivationError:Error});
const fiber = vendor("fiber"), util = vendor("utils");
const DisposableList = classFrom(util,"DisposableList");
const utils = from(util,["buildOuterStack","isObject","handleError","composeError"]);
const enumNode = only(fiber,n=>ts.isEnumDeclaration(n) && n.name.text==="FiberState");
const FiberState = load(enumNode.getText(),"FiberState");
const misc = parse(fs.readFileSync(path.join(root,"vendor/cosmokit/src/misc.ts"),"utf8"));
const propertyFn = only(misc,n=>ts.isFunctionDeclaration(n) && n.name?.text==="defineProperty" && n.body);
const effectInertia = new WeakMap();
const effectMethods = ["_execute","effect","assertActive"].map(name => only(fiber,n=>ts.isMethodDeclaration(n) && n.name.text===name && n.body).getText());
const {symbols} = from(util,["symbols"]);
const trace = from(util,["isObject","getPropertyDescriptor","getTraceable","withProps","withProp","createShadow","createShadowMethod","createTraceable"],{symbols});
const Context = methods(vendor("context"),["extend"],{symbols,...trace});
const defineProperty = load(propertyFn.getText(),"defineProperty");
const Service = classFrom(vendor("service"),"Service",{symbols,defineProperty});
const scopeApi = from(scopes,["scope","createScope"],{...scoped,kScope});
const Fiber = load("class Fiber {"+effectMethods.join("\n")+"}","Fiber",{
  ...utils,...from(fiber,["runDisposable"],{effectInertia}),effectInertia,
  FiberState,symbols,CordisError:Error,
  ...from(misc,["isNullable"]),defineProperty,
});

const defs = [
  "open HarnessSecurity.ScopedRegistration HarnessSecurity",
  "def scopeFor : Nat → Option Nat | 0 => none | 1 | 2 => some 11 | 3 => some 12 | 4 => some 13 | _ => some 14",
  "def fixtureSlot (scope : Option Nat) (key : String) (es : List Edit) := localSlot scopeFor scope key 0 none es",
  "def atSlot (scope : Option Nat) (key : String) (es : List Edit) := ((fixtureSlot scope key es).map (fun s => #[s.token,s.call.context,s.call.entry.definition,if s.call.entry.conditional then 1 else 0])).getD #[]",
  "def visible (key : String) (es : List Edit) := lookup scopeFor es [(13,[])] 11 [] key",
  "def direct (key : String) (es : List Edit) := ((ToolScope.executable (visible key es)).map (fun id => #[id.definition])).getD #[]",
  "def lifeObs (ops : List DelegationPreset.Op) := let s := ops.foldl DelegationPreset.advance {}; #[s.users,if s.listed then 1 else 0]",
  "def stepRead (key : String) (thenEs nowEs : List Edit) (closed : Bool) := Id.run do",
  "  let some r := visible key thenEs | return #[]",
  "  let c : StepAdmission.Candidate := ⟨key,r.definition,r.conditional,some true,false⟩",
  "  let some admitted := StepAdmission.resolve false [c] | return #[]",
  "  return (StepAdmission.view closed 11 11 (fun n => (visible n nowEs).map (·.definition)) admitted).toArray.map (·.identity.definition)",
];
const audit = oracle(out,"ScopedRegistrationObservations","ScopedRegistration",defs);
const I=(ctx,id,key="alpha",conditional=false,bad="")=>({ctx,id,key,conditional,bad});
const U=undo=>({undo});
const cases = [
  [I(0,1),I(4,2),I(1,3),I(2,4),U(2),I(2,3),U(2),U(5),U(1),U(0),I(5,5)],
  [I(1,1,"alpha",true),I(3,1),I(1,1,"beta"),U(0),I(2,1,"alpha",true),U(0),U(4),U(1)],
  [I(2,1,"run_code"),I(2,1,"alpha",false,"schema"),I(1,1,"alpha",false,"meta"),I(1,1,"alpha",false,"zero"),I(1,1,"alpha",false,"infinite"),I(2,1,"alpha",false,"render"),I(2,1,"alpha",false,"disposed"),I(1,1,"alpha",false,"unloading"),I(1,1,"alpha",false,"null"),I(2,1)],
];
async function compare(events, number) {
  const keys = new Map([11,12,13,14].map(id=>[id,{}]));
  const scopesByContext=[undefined,11,11,12,13,14];
  const fibers=[];
  const layers = new Layers(s=>new Layer(s),()=>{});
  const contexts = scopesByContext.map(id=>{
    const f=Object.assign(new Fiber(),{uid:1,state:FiberState.ACTIVE,_disposables:new DisposableList(),ctx:{logger:{error:err=>{throw err;}}}});
    fibers.push(f);
    const base=Object.assign(new Context(),{effect:f.effect.bind(f),reflect:{props:{},provide(){}}});
    if(id===undefined)return base;
    base.plugin=()=>({ctx:base,dispose(){}});
    return scopeApi.createScope(base,keys.get(id)).ctx;
  });
  // The parent and child start on the same retained revision. After a roster
  // replacement, a new mount of the parent moves it to another scope key.
  const presets=new Presets();
  const generation=n=>({key:keys.get(n),users:0,retired:false,mount:{presetId:"standard"},scope:{dispose:()=>{}}});
  const first=generation(13),second=generation(14);
  presets.generations=new Map([[first.key,first],[second.key,second]]);
  presets.definitions=new Map([["standard",{generation:first}]]);
  presets.bindings=new Map();
  presets.diagnostic=async()=>undefined;
  const parent={...contexts[0],[kScope]:{}};
  const life=[];
  function observeLife(op) {
    life.push(op);
    audit.observe("lifeObs ["+life.join(",")+"]",[first.users,presets.generations.has(first.key)?1:0]);
  }
  await presets.mount(parent,"standard");
  observeLife("(.acquire 0)");
  first.retired=true;
  presets.definitions.set("standard",{generation:second});
  await presets.collect(first);
  observeLife(".retire");
  assert.equal(presets.composeFrom(contexts[1],parent),"standard");
  observeLife("(.acquire 1)");
  await presets.mount(parent,"standard");
  observeLife("(.release 0)");
  assert.equal(presets.generationFor(parent),second);
  assert.equal(presets.generationFor(contexts[1]),first);
  const childKey=scoped.scopeParentOf(keys.get(11));
  audit.observe("((DelegationPreset.joinParent (some 13) (· == 13) false true).map (fun n => #[n])).getD #[]",
    [...keys].filter(([,k])=>k===childKey).map(([n])=>n));
  const raw=Reflect.construct(Service,[contexts[0],"tools"],Tools);
  raw.layers=layers;
  const services=contexts.map(ctx=>trace.getTraceable(ctx,raw));
  if(number===0)await require("./dynamic-tools-compare.cjs")({out,moduleFrom,from,file,methods,trace,rawService:raw,contexts,services,keys,layers,scoped,Context,toolSchema:{...toolSchema,...schema}});
  const handles=new Map(), registrations=new WeakMap(), definitions=new Map(), steps=[];
  const child=keys.get(11), key="alpha", terms=[];
  // Reuse the original definition object on deliberately repeated registrations.
  function definition(e) {
    const name=JSON.stringify([e.key,e.id,e.bad]);
    if (!definitions.has(name)) {
      const output={schema:e.bad==="schema"?{type:"invalid"}:{type:"string"},render:e.bad==="render"?null:()=>[]};
      if(e.bad==="meta")output.presentationMeta=false;
      definitions.set(name,{id:e.id,name:e.key,output:e.bad==="null"?null:output,
        timeoutMs:e.bad==="zero"?0:e.bad==="infinite"?Infinity:undefined});
    }
    return definitions.get(name);
  }
  for (let i=0;i<events.length;i++) {
    const e=events[i];
    if (e.undo !== undefined) {
      handles.get(e.undo)?.();
      terms.push("(.undo "+e.undo+")");
    } else {
      const def=definition(e);
      fibers[e.ctx].uid=e.bad==="disposed"?null:1;
      fibers[e.ctx].state=e.bad==="unloading"?FiberState.UNLOADING:FiberState.ACTIVE;
      let dispose;
      try {dispose=services[e.ctx].register(def,e.conditional?{when:()=>true}:{});}
      catch(err){assert.ok(err instanceof Error);}
      const scope=keys.get(scopesByContext[e.ctx]);
      if(dispose) {
        handles.set(i,dispose);
        const reg=(scope===undefined?layers.global:layers.peek(scope)).tools.get(e.key);
        assert.equal(reg.definition,def);
        registrations.set(reg,[i,e.ctx]);
      }
      const faults={disposed:"ownerLive := false",unloading:"unloading := true",schema:"schema := false",meta:"hasMeta := true",render:"render := false",
        zero:"timed := true, positive := false",infinite:"timed := true, finite := false",null:"readsComplete := false"};
      terms.push("(.install ⟨"+[e.ctx,literal(e.key),"⟨"+e.id+","+e.conditional+"⟩","{"+(faults[e.bad]??"")+"}"].join(",")+"⟩)");
    }
    const prefix="history"+number+"_"+i;
    defs.push("def "+prefix+" : List Edit := ["+terms.join(",")+"]");
    for(const n of [undefined,11,12,13,14]) {
      const scope=keys.get(n),layer=scope===undefined?layers.global:layers.peek(scope);
      for(const name of [key,"beta","run_code"]) {
        const r=layer?.tools.get(name);
        audit.observe("atSlot "+(n===undefined?"none":"(some "+n+")")+" "+literal(name)+" "+prefix,
          r?[...registrations.get(r),r.definition.id,r.when===undefined?0:1]:[]);
      }
    }
    const direct=services[1].executable(key,child);
    audit.observe("direct "+literal(key)+" "+prefix,direct?[direct.id]:[]);
    if(i%3===0)steps.push({prefix,set:await services[1].resolve({agent:child,signal:new AbortController().signal}),closed:false});
    for (const s of steps) {
      if(i===events.length-1){s.set.dispose();s.closed=true;}
      const body=services[1].executable(key,child,s.set);
      audit.observe("stepRead "+literal(key)+" "+s.prefix+" "+prefix+" "+s.closed,body?[body.id]:[]);
    }
  }
  // Deliver the owner’s captured effect disposers, in Cordis disposal order.
  for(const dispose of fibers[1]._disposables.clear()) await dispose();
  observeLife("(.release 1)");
}
(async()=>{
  for(const [i,events] of cases.entries())await compare(events,i);
  console.log("Scoped registration and acquired-step observations: "+audit.write());
})().catch(err=>{console.error(err);process.exitCode=1;});
