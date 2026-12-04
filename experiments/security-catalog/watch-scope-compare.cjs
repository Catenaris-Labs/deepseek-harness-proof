// Run the installed wire lookup, service method and iterator together. All
// deployment services and filesystem I/O use nominal in-memory values.
const assert = require("node:assert/strict");
const [compiler, source, out] = process.argv.slice(2);
const { ts, only, decl } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file, load, declarations } = require("./source-fixture.cjs")(compiler, source);
const { oracle } = require("./oracle.cjs");
class RemoteError extends Error {
  constructor(code, message) { super(message); this.code = code; }
}
const Feed = require("./workspace-feed-fixture.cjs")(compiler, source, RemoteError);
const tree = file("api/workspace-files/src/index.ts");
const klass = only(tree, n => ts.isClassDeclaration(n) && n.name?.text === "WorkspaceFiles");
const ctor = only(klass, ts.isConstructorDeclaration);
const method = decl(klass, "changes");
assert.deepEqual(ts.getDecorators(method).map(d => d.getText()), ["@Remote({ mode: 'stream' })"]);
const Service = load(decl(tree, "workspaceFileScopeOf").getText() +
  "\nclass Service extends Base {" + ctor.getText() + "\n" + method.getText() + "}", "Service",
  { Base: class {}, Remote: () => () => {}, WorkspaceChangeFeed: Feed });

const access = file("api/gateway/src/access.ts");
const callResources = load(declarations(access, ["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]), "callResources");
const paramNames = method.parameters.map(p => p.name.getText());
assert.deepEqual(paramNames, ["workspaceFileScope","path","signal"]);

const check = oracle(out, "WatchScopeObservations", "WatchScope", [
  "open WatchScope",
  'private def groupIds (sid : String) := ((Resolution.selectedSources (resourcePlan [] []) ' +
    '(fun k => if k == "workspaceFileScopeId" then some (.str sid) else some (.str "entry"))).lookup "session").join.getD []',

  "private def store (live stored : Bool) (cache : Option (Option String)) (cwd : Option String) : Store := " +
    "⟨fun sid => some (if live && sid == \"S\" then some 1 else none), fun _ => some \"live\", " +
    "fun sid => some (if stored && sid == \"S\" then some ⟨2,cwd⟩ else none), fun _ => cache, some \"base\"⟩",
  "private def fs (stage kind : String) (inside : Bool) : Backend := " +
    "⟨fun r => if stage == \"rootFail\" then none else some (\"root:\" ++ r), " +
    "fun r p => if stage == \"targetFail\" then none else some (r ++ \"/\" ++ p), " +
    "fun _ => if stage == \"statFail\" then none else some (if kind == \"missing\" then none else some kind), " +
    "fun _ _ => inside, fun _ => !(stage == \"watchFail\" || stage == \"listenerFail\")⟩",
  "private def stops (stage : String) : Stops := ⟨stage == \"before\",stage == \"rootCancel\"," +
    "stage == \"targetCancel\",stage == \"statCancel\",stage == \"watchCancel\"⟩"
]);

async function run({live=false, stored=true, cached, cwd="header", sid="S", stage="", kind="file", inside=true}) {
  const ctrl = new AbortController();
  const liveObject = {}, header = { cwd }, events = [], acquired = [];
  let lookup, registered = false, cleanup = 0, scope, ready, fsSignal;
  const store = {
    sessions: {get: id => {assert.equal(id, sid); events.push("live"); return live && id === "S" ? liveObject : undefined;}},
    sessionPersistence: {stat: async (id, options) => {
      assert.equal(id,sid); assert.equal(options,undefined); events.push("stat");
      return stored && id === "S" ? { header } : undefined;
    }},
    sessionProjectionCache: {cachedSnapshot: (h, keys) => {
      assert.equal(h,header); assert.deepEqual(keys,["workingDirectory"]); events.push("cache");
      if (cached === false) throw Error("fixture");
      return { values: { workingDirectory: cached } };
    }}
  };
  function boundary(point, signal) {
    assert.ok(signal instanceof AbortSignal);
    fsSignal ??= signal; assert.equal(signal,fsSignal);
    if (stage === point+"Cancel") ctrl.abort();
    if (stage === point+"Fail") throw Error("fixture");
  }
  const ctx = {
    on() {}, effect() {}, logger: { error:e=>{throw e} }, get: k => store[k],
    sandboxPolicy: {workspaceRoot:"base",resolve: ({session})=>{
      assert.equal(session,liveObject); events.push("policy"); return {workspaceRoot:"live"};
    }},
    inject: (names, fn) => { assert.deepEqual(names,["sessions","typert"]); fn(ctx); },
    typert: {lookups:{register: (key, item) => {
      assert.equal(key,"workspaceFileScope");
      assert.equal(item.parameter,key); assert.equal(item.wire,"workspaceFileScopeId");
      assert.equal(item.resource,"session");
      assert.equal(item.hostTypeSymbol,"@deepseek-ai/dsh-api-workspace-files#WorkspaceFileScope");
      assert.equal(item.wireTypeSymbol,"@deepseek-ai/dsh-session/types#SessionId");
      lookup = item;
    }}},
    fs: {
      resolve: async (input, options) => {
        if (!Object.hasOwn(options,"cwd")) {
          assert.equal(input,scope.workspaceRoot); boundary("root",options.signal);
          return {targetKey:"root:"+input};
        }
        assert.equal(options.cwd,scope.workspaceRoot); assert.equal(input,"entry"); boundary("target",options.signal);
        return {targetKey:options.cwd+"/"+input};
      },
      stat: async (t, signal) => {assert.equal(t.targetKey,scope.workspaceRoot+"/entry"); boundary("stat",signal);
        return kind === "missing" ? undefined : {type:kind,version:"v"};},
      contains: (r,t) => {assert.equal(kind,"directory");assert.equal(r.targetKey,"root:"+scope.workspaceRoot);
        assert.equal(t.targetKey,scope.workspaceRoot+"/entry");return inside;},
      watch: async (t,cb,signal) => {boundary("watch",signal); acquired.push(t.targetKey);
        if (stage === "listenerFail") cb(Error("fixture"));
        registered = true; return async()=>{cleanup++};}
    }
  };
  const service = new Service(ctx, {});
  const descriptor = { invocation:{kind:"direct"}, cancellation:{parameter:paramNames[2]}, parameters:[
    {wire:lookup.wire,lookup:paramNames[0]}, {wire:paramNames[1]}]};
  const resources = callResources({resources:{entries:()=>[]},lookups:{get:k=>k === paramNames[0] ? lookup : undefined}},
    undefined, descriptor, {workspaceFileScopeId:sid,path:"entry"}, ctrl.signal);
  assert.deepEqual(resources,[{kind:"session",id:sid}]);
  check.observe("(groupIds "+JSON.stringify(sid)+").toArray.map (fun x => x.getD "+JSON.stringify("")+")",
    resources.map(r=>r.id));
  if (stage === "before") ctrl.abort();
  try {
    scope = await lookup.resolve(sid);
    if (scope !== undefined) {
      assert.equal(scope.sessionId,sid);
      const stream = service.changes(scope,"entry",ctrl.signal);
      try {
        const first = await stream.next();
        if (!first.done) {
          assert.deepEqual(first.value,{kind:"ready"});
          assert.equal(acquired.length,1); ready = acquired[0];
        }
      } finally { await stream.return(); }
    }
  } catch (e) {
    if (!(e.message === "fixture" || e.name === "AbortError" ||
      ["workspace-file/outside-workspace","workspace-file/watch-unsupported"].includes(e.code))) throw e;
  }
  assert.deepEqual(events, live && sid === "S" ? ["live","policy"] :
    stored && sid === "S" ? ["live","stat","cache"] : ["live","stat"]);
  assert.equal(cleanup, Number(registered));
  const str = JSON.stringify;
  const opt = x => x == null ? "none" : "(some "+str(x)+")";
  const cache = cached === false ? "none" : "(some "+opt(cached)+")";
  const model = "(store "+live+" "+stored+" "+cache+" "+opt(cwd)+")";
  const q = scope ? "some ⟨"+str(sid)+","+str(scope.workspaceRoot)+"⟩" : "none";
  check.observe("(scopeOf "+model+" "+str(sid)+" == "+q+")",true);
  const value = ready === undefined ? "none" :
    "some ⟨⟨"+str(sid)+","+str(scope.workspaceRoot)+"⟩,"+str("root:"+scope.workspaceRoot)+","+str(ready)+"⟩";
  check.observe("(start "+model+" (fs "+str(stage)+" "+str(kind)+" "+inside+") (stops "+str(stage)+") "+
    str(sid)+' "entry" == '+value+")",true);
}
(async()=>{
  for (const setup of [{live:true,cached:false},{cached:"cache"},{cached:""},{cwd:""},{cwd:null},
    {cached:false},{stored:false},{sid:"different"}]) {
    for (const stage of ["","before","rootFail","rootCancel","targetFail","targetCancel","statFail","statCancel",
      "watchFail","listenerFail","watchCancel"]) await run({...setup,stage});
    for (const kind of ["directory","missing"]) for (const inside of [true,false]) await run({...setup,kind,inside});
  }
  console.log("Workspace wire lookup and watch setup observations:",check.write());
})().catch(e=>{console.error(e);process.exitCode=1});
