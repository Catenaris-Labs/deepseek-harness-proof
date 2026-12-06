const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {bus,installCheckpoint,installTimeout} = require("./waterfall-fixture.cjs")(compiler,dsh);
const q = JSON.stringify;
const source = file("util/values/src/index.ts");
function bindings(unit,ids) {
  return load(declarations(unit,ids),"({"+ids.join(",")+"})");
}
const copy = bindings(source,["snapshotJsonValue","walkJsonValue","hasIntrinsicConstructor","isIntrinsicObjectPrototype",
  "hasPlainArrayPrototype","hasPlainObjectPrototype","enumerableStringKeys","deepFreeze"]);
// Run an instrumented twin alongside the unmodified function. The probes sit
// inside assign and immediately before pop, after the source has already
// obtained the input value and key. They never read the source property again.
const {decl,only,ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const walkNode = decl(source,"walkJsonValue"), assign = decl(walkNode,"assign").initializer.body;
const pop = only(walkNode,n => ts.isCallExpression(n) && n.expression.getText() === "frames.pop");
const inserts = [[assign.statements[0].getStart(),"report(parent === undefined ? '' : String(parent.key), current, item);"],
  [pop.parent.getStart(),"reportClose();"]].sort((a,b)=>b[0]-a[0]);
let instrumented = walkNode.getText();
for (const [position,probe] of inserts) {
  const i = position - walkNode.getStart();
  instrumented = instrumented.slice(0,i)+probe+instrumented.slice(i);
}
let assignment, closeFrame;
const tapped = load(instrumented,"walkJsonValue",{...copy,report:(...args)=>assignment(...args),reportClose:()=>closeFrame()});
let matchingTraces = 0;
function compareTrace(make,pre,expected) {
  const {root,objects} = fixture(make), trace = [];
  assignment = (key,current,item) => {
    if (item !== null && typeof item === "object") {
      const id=objects.indexOf(current);
      assert.ok(id >= 0 && !objects.includes(item));
      trace.push("(.openNode "+q(key)+" "+id+" "+Array.isArray(item)+")");
    } else if (typeof item === "number") {
      trace.push("(.number "+q(key)+" "+q(String(item))+" true false)");
    } else {
      trace.push("(.atom "+q(key)+" "+q(q(item))+")");
    }
  };
  closeFrame = () => trace.push(".close");
  let actual;
  try {actual=tapped(root,true);} catch(error) {assert.equal(error.message,"fixture read");}
  assert.deepEqual(actual,expected);
  if (pre.ok) { assert.deepEqual(trace,pre.events); matchingTraces++; }
}
const pipe = file("core/tools/src/pipeline.ts");
const Pipeline = methods(pipe,["get","resolveExecution","createExecution","serviceAsk","prepare","dispatch",
  "callerCancelled","dispatchToolBody"],{...copy,...bindings(pipe,["createExecutionToken","isAborted","fuseToolSignals"]),
  scopeTarget:(_tools,agent) => agent,toolErrorResult:error => {throw error;}});
const lines = ["import SnapshotFreeze","open HarnessSecurity SnapshotIsolation",
  'private def original : Heap := fun _ => ⟨"input",(fun _ => some (.atom "old")),[]⟩',
  'private def changed : Row := ⟨"input",(fun _ => some (.atom "changed")),[]⟩',
  "private def inspect (s : State) (h : Heap) (p : List String) := match follow h s.root p with",
  '  | none => "missing" | some (.atom a) => "atom:" ++ a | some (.ref n) => (h n).kind ++ ":" ++ toString n'];
const array = xs => "["+xs.join(",")+"]";
const freeze=require("./freeze-compare.cjs")({source,load,declarations,copy,lines,check});
let count = 0, tests = 0, pathsChecked = 0;
function fixture(make) {
  const objects = [];
  const own = v => {objects.push(v);return v;};
  const root = make(own);
  return {root,objects};
}
// Independent ordered read description for the fixture domain. JS prototype,
// descriptor, and host failures yield invalid observations.
function prepare(make) {
  const {root,objects} = fixture(make), events = [], paths = [], active = new Set();
  function emit(x,key,p) {
    paths.push(p);
    if (typeof x === "number") {
      events.push("(.number "+q(key)+" "+q(String(x))+" "+Number.isFinite(x)+" "+Object.is(x,-0)+")");
      return Number.isFinite(x) && !Object.is(x,-0);
    }
    if (x === null || ["string","boolean"].includes(typeof x)) {
      events.push("(.atom "+q(key)+" "+q(q(x))+")");return true;
    }
    const invalid = () => {events.push(".invalid");return false;};
    if (typeof x !== "object") return invalid();
    const id = objects.indexOf(x);
    assert.ok(id >= 0);
    const arr = Array.isArray(x), keys = Reflect.ownKeys(x);
    if (arr ? Object.getPrototypeOf(x) !== Array.prototype || keys.length !== x.length+1 :
      ![null,Object.prototype].includes(Object.getPrototypeOf(x)) ||
        keys.some(k=>typeof k !== "string" || !Object.prototype.propertyIsEnumerable.call(x,k))) return invalid();
    events.push("(.openNode "+q(key)+" "+id+" "+arr+")");
    if (active.has(x)) return false;
    active.add(x);
    const children = arr ? Array.from({length:x.length},(_,i)=>String(i)) : keys;
    for (const k of children) {
      if (!Object.hasOwn(x,k)) return invalid();
      let child;
      try {child=x[k];} catch {return invalid();}
      if (!emit(child,k,[...p,k])) return false;
    }
    active.delete(x);
    events.push(".close");
    return true;
  }
  const ok = emit(root,"",[]);
  return {ok,events,paths:[...paths,["absent"]],base:objects.length+1};
}
function reader(root,objects,base) {
  const ids = new Map(objects.map((obj,i)=>[obj,i]));
  let next = base;
  function number(x) {
    if (x === null || typeof x !== "object" || ids.has(x)) return;
    ids.set(x,next++);
    for (const k of Object.keys(x)) number(x[k]);
  }
  number(root);
  const observe = p => {
    let x=root;
    for (const k of p) {
      if (x === null || typeof x !== "object" || !Object.hasOwn(x,k)) return "missing";
      x=x[k];
    }
    if (x === null || typeof x !== "object") return "atom:"+q(x);
    return (Array.isArray(x)?"array:":"object:")+ids.get(x);
  };
  ids.base=base;
  observe.ids=ids;
  return observe;
}
function editCaller(objects) {
  const touched = [];
  objects.forEach((obj,index) => {
    for (const key of Object.keys(obj)) {
      if (Object.getOwnPropertyDescriptor(obj,key).writable) {
        assert.ok(Reflect.set(obj,key,"changed"));
        touched.push(index);
      }
    }
  });
  return [...new Set(touched)];
}
function check(term) {lines.push("#guard "+term);count++;}
function compare(pre,result,objects,edit,early) {
  const i = tests++, {events,paths,ok,base} = pre;
  lines.push("private def s"+i+" := walk (start "+base+" original) "+array(events));
  check("s"+i+".isSome == "+(result !== undefined));
  assert.equal(ok,result !== undefined);
  if (!ok) return;
  const observe = reader(result,objects,base);
  const projected = "p"+i;
  lines.push("private def "+projected+" : List (List String) := "+array(paths.map(p=>array(p.map(q)))));
  check("(s"+i+".map (fun s => "+projected+".map (inspect s s.heap))) == some "+array(paths.map(p=>q(observe(p)))));
  const touched = edit();
  const writes = array(touched.map(n=>"("+n+",changed)"));
  check("(s"+i+".map (fun s => "+projected+".map (inspect s (change s.heap "+writes+")))) == some "+array(paths.map(p=>q(observe(p)))));
  freeze.snapshot(i,result,observe.ids,paths,observe,early);
  pathsChecked += 2*paths.length;
}
function shared(own) {
  const nested=own({path:"draft",flags:own([true,2])});
  return own({left:nested,right:nested});
}
function changing(own) {
  let reads=0;
  const shared=own({get value() {return ++reads;}});
  return own([shared,shared]);
}
function run(make) {
  const pre=prepare(make), data=fixture(make);
  let result;
  try {result=copy.snapshotJsonValue(data.root);} catch(error) {assert.equal(error.message,"fixture read");}
  compareTrace(make,pre,result);
  if (result !== undefined) assert.equal(copy.deepFreeze(result),result);
  compare(pre,result,data.objects,()=>editCaller(data.objects));
}
const cases = [
  ()=>null,()=>true,()=>"",()=>4.25,()=>0,()=>-0,()=>Infinity,()=>NaN,()=>undefined,
  own=>own([]),own=>own({}),own=>own(Object.assign(Object.create(null),{"0":"zero",empty:null})),
  shared,changing,
  own=>{const root=own({});root.self=root;return root;},
  own=>{const a=own([]),b=own({a});a.push(b);return b;},
  own=>{const a=own([]);a.length=3;return a;},
  own=>{const a=own({});Object.defineProperty(a,"quiet",{value:1});return a;},
  own=>own({get value(){throw Error("fixture read");}}),
];
// Enumerate mixed array/record containers, with a repeated child, a shared
// descendant, or a back edge at either depth. All source references are real.
for (let shape=0;shape<8;shape++) for (const repeat of [false,true]) for (let edge=0;edge<4;edge++) {
  cases.push(own => {
    const [root,left,right] = [1,2,4].map(bit => own(shape & bit ? [] : {}));
    function append(obj,key,value) { if (Array.isArray(obj)) obj.push(value); else obj[key]=value; }
    append(root,"first",left); append(root,"second",repeat ? left : right);
    append(left,"content",edge === 2 ? root : right);
    append(right,"detail",[17,false,"leaf",left][edge]);
    return root;
  });
}
async function atApproval(make) {
  const pre=prepare(make), data=fixture(make);
  const pipeline=new Pipeline(), ctx=bus(), caller=new AbortController(), agent={session:{}};
  let finished, touched, before, after, retained, asked=false;
  const tool={execute(args,frame) {
    assert.equal(frame.arguments,args);
    after=args;
    return {content:[]};
  }};
  pipeline.ctx=ctx;
  pipeline.tools={checkGuards:()=>undefined};
  pipeline.source={get:()=>tool};
  for(const name of ["deferredContexts","contentFinalizers","contentProjectors","cancellationStates"])
    pipeline[name]=new WeakMap();
  pipeline.concludingExecutions=new WeakSet();
  pipeline.createSuccessResult=(_e,_t,result)=>result;
  pipeline.normalizeDispatchResult=(_e,result)=>result;
  pipeline.wrapperFailureResult=(_e,error)=>{throw error;};
  ctx.tools={get:()=>({timeoutMs:50})};
  ctx.sessions={flush:async()=>{}};
  ctx.get=()=>({async request() {
    asked=true;
    await Promise.resolve();
    touched=editCaller(data.objects);
    retained=freeze.attempt(before);
    assert.ok(touched.length);
    return "allowed-once";
  }});
  ctx.on("tools/pre-execute",frame=>{before=frame.arguments;return {kind:"ask"};});
  installTimeout(ctx);installCheckpoint(ctx);
  finished=await pipeline.prepare({name:"probe",callId:"fixture",arguments:data.root,agent,signal:caller.signal});
  assert.ok(asked);
  assert.equal(finished.kind,"dispatch");
  await pipeline.dispatch(finished.exec);
  assert.equal(after,before);
  assert.ok(Object.isFrozen(after));
  assert.ok(!data.objects.includes(after));
  // The edits have already happened inside the pending ask.
  compare(pre,after,data.objects,()=>touched,retained);
}
(async()=>{
  for(const make of cases) run(make);
  for(const make of [shared,changing]) await atApproval(make);
  freeze.standalone();
  fs.writeFileSync(path.join(out,"SnapshotObservations.lean"),lines.join("\n")+"\n");
  console.log("Argument snapshot:",tests,"cases,",pathsChecked,"path lookups,",count,"Lean guards,",matchingTraces,"complete source event traces");
})().catch(error=>{console.error(error);process.exitCode=1;});
