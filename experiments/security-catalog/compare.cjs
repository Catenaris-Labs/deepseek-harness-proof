// Run selected production functions offline against their projections. All
// data and authorities here are fixtures, including the credential strings.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, dsh, out] = process.argv.slice(2);
const {ts, parse, decl} = require("../lemmascript-catalog/source.cjs")(compiler);

function load(code, names, bindings = {}) {
  const js = ts.transpileModule(code, {compilerOptions:{target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS}}).outputText;
  return Function("exports",...Object.keys(bindings),js + "\nreturn {" + names.join(",") + "};")({},...Object.values(bindings));
}
function from(root,file,name) {
  return decl(parse(fs.readFileSync(path.join(root,"packages",file),"utf8")),name).getText();
}
const program = fs.readFileSync(path.join(out,"SecurityProgram.ts"),"utf8");
const projection = load(program,parse(program).statements.map(s=>s.name.text));
const {literal,expr,oracle} = require("./oracle.cjs");
const lean = oracle(out,"CatalogObservations");
let cases = 0;
function equal(actual,expected,term,observable = actual) {
  lean.observe(term,observable);
  assert.deepEqual(actual,expected);
  cases++;
}
const {getBranch, callable, admits, trusted} = load(
  "class Actual {" +
  from(pi,"coding-agent/src/core/session-manager.ts","getBranch") +
  from(pi,"coding-agent/src/core/agent-session.ts","_getCallableTools") +
  from(pi,"coding-agent/src/core/settings-manager.ts","loadFromStorage") +
  from(dsh,"core/tools/src/index.ts","admits") +
  "}\nconst {getBranch, _getCallableTools:callable, admits}=Actual.prototype; const trusted=Actual.loadFromStorage;",
  ["getBranch","callable","admits","trusted"]);
for (const active of [false,true]) for (const kind of ["direct","codemode","deferred","hidden"]) {
  const tool = {name:"tool"};
  const receiver = {_toolRegistry:new Map([[tool.name,tool]]),_getToolExposure:()=>kind};
  equal(callable.call(receiver,new Set(active?[tool.name]:[])).length === 1,projection.piCallable(kind,active),expr("piCallable",kind,active));
}
let lockCalls = 0;
for (const scope of ["global","project"]) for (const trust of [false,true]) {
  lockCalls = 0;
  trusted({withLock:(_,read)=>{lockCalls++;read(undefined);}},scope,trust);
  equal(lockCalls === 0,projection.piSkipSettings(scope,trust),expr("piSkipSettings",scope,trust));
}
const parents = {root:null,left:"root",right:"root",leaf:"left"};
for (const change of [false,true]) {
  const byId = new Map(Object.entries(parents).map(([id,parentId])=>[id,{id,parentId,payload:id === "right" && change ? "changed" : id}]));
  for (const fromId of ["leaf","left","right","missing","",undefined]) {
    const trail = [];
    let id = fromId ?? "leaf";
    while (projection.piFollowParent(id) && byId.has(id)) {
      const row = byId.get(id);
      trail.push(row);
      id = row.parentId ?? "";
    }
    const actual = getBranch.call({byId,leafId:"leaf"},fromId);
    const arms = [...byId].map(([k,v])=>"if k = "+literal(k)+" then some ⟨"+
      literal(v.parentId ?? "")+","+literal(v.payload)+"⟩ else ").join("");
    const term = "((ancestors (fun k => "+arms+"none) "+byId.size+" "+
      literal(fromId ?? "leaf")+").reverse.map (·.payload)).toArray";
    equal(actual,trail.reverse(),term,actual.map(r=>r.payload));
  }
}
for (const allow of [undefined,new Set(),new Set(["t"])]) for (const deny of [undefined,new Set(),new Set(["t"])]) {
  const flags = [allow !== undefined,allow?.has("t") ?? false,deny !== undefined,deny?.has("t") ?? false];
  equal(admits.call({restrictions:[{allow,deny}]},"t"),!projection.dshRejectFilter(
    ...flags),"!("+expr("dshRejectFilter",...flags)+")");
}
const {maskCredential,applyPermissionEvent,captureDelegatedPolicyOverrides} = load([
  from(dsh,"credentials/credentials-local/src/index.ts","maskCredential"),
  from(dsh,"interaction/permission-presets/src/index.ts","applyPermissionEvent"),
  from(dsh,"subagent/subagent/src/child-agent.ts","captureDelegatedPolicyOverrides")
].join("\n"),["maskCredential","applyPermissionEvent","captureDelegatedPolicyOverrides"]);
for (const prefix of ["","ab-","🚲_"]) for (const length of [0,1,15,16,17,18,40]) {
  const value = prefix+"🟢".repeat(length);
  const chars = Array.from(value);
  const head = chars.findIndex(c => c === "-" || c === "_")+1;
  const expected = projection.dshPreviewVisible(chars.length,head) ?
    chars.slice(0,head+5).join("")+"•".repeat(chars.length-head-9)+chars.slice(-4).join("") :
    "•".repeat(chars.length);
  equal(maskCredential(value),expected,"String.ofList (masked "+literal(value)+".toList "+head+")");
}
for (const type of ["tool/result","permission/preset","sandbox/mode","approval/policy","session/end-seed"]) {
  const state = {approval:null,preset:null,sandbox:null,seeded:false};
  const next = applyPermissionEvent(state,{type,data:{preset:"p",policy:"p",mode:"p"}});
  const changed = Object.keys(next).filter(k=>next[k] !== state[k]);
  equal(changed,[projection.dshChangedField(type)].filter(Boolean),expr("dshChangedField",type),changed[0] ?? "");
}
for (const service of [false,true]) {
  const parent = {ctx:{get:k=>k === "approval" && service ? {} : undefined}};
  equal(captureDelegatedPolicyOverrides(parent).approvalPolicy ?? "",projection.dshChildApproval(service),expr("dshChildApproval",service));
}
const {evaluate} = load("class Actual {" + from(dsh,"api/remote-access/src/index.ts","evaluate")+
  "} const {evaluate} = Actual.prototype;",["evaluate"],{
  sameResource:(a,b)=>a.kind === b.kind && a.id === b.id,
  ALLOWED:{kind:"allow"}, FAILED:{kind:"failed"}
});
const resource = {kind:"session",id:"fixture"};
const options = [
  {id:"other",action:"read"}, {id:"fixture",action:"write"},
  ...["absent","allow","deny","throw"].map(condition=>({id:"fixture",action:"read",condition}))
];
for (const first of options) for (const second of options) {
  const rows = [first,second];
  const bindings = rows.map(r=>({resource:{kind:"session",id:r.id},role:{actions:[r.action]},
    condition:r.condition === "absent" ? undefined : ()=>{
      if (r.condition === "throw") throw Error("fixture");
      return {kind:r.condition};
    }}));
  let expected = "refuse";
  for (const row of rows) {
    const skip = projection.dshSkipBinding(projection.dshSameResource("session",row.id,"session","fixture"),[row.action],"read");
    const result = projection.dshBindingStep(skip,row.condition !== "absent",row.condition === "throw",row.condition ?? "");
    if (result === "allow" || result === "fail") {
      expected = result === "allow" ? "allow" : "failed";
      break;
    }
  }
  const outcome = evaluate.call({report(){}},{},bindings,"read",resource,undefined).kind;
  const inputs = rows.map(r=>"⟨\"session\","+literal(r.id)+",#["+literal(r.action)+"],"+
    (r.condition !== "absent")+","+(r.condition === "throw")+","+literal(r.condition ?? "")+"⟩");
  equal(outcome,expected,'accessScan "session" "fixture" "read" ['+inputs.join(",")+']',outcome === "allow");
}
async function compareDefaultTrust() {
  const {resolveProjectTrusted} = load(from(pi,"coding-agent/src/core/project-trust.ts","resolveProjectTrusted"),
    ["resolveProjectTrusted"],{hasTrustRequiringProjectResources:()=>true,SETTINGS_DEFAULTS:{defaultProjectTrust:"ask"},
    selectProjectTrustOption:async (_,ctx)=>ctx.choice,saveProjectTrustPromptResult(){}});
  for (const saved of [null,false,true]) for (const hasUI of [false,true]) for (const selected of [undefined,false,true]) {
    const projectTrustContext = {hasUI,choice:selected === undefined ? undefined : {trusted:selected}};
    const actual = await resolveProjectTrusted({cwd:"fixture",trustStore:{get:()=>saved},projectTrustContext});
    equal(actual,projection.piStockTrust(saved !== null,saved ?? false,hasUI,selected !== undefined,selected ?? false),
      expr("piStockTrust",saved !== null,saved ?? false,hasUI,selected !== undefined,selected ?? false));
  }
}
compareDefaultTrust().then(()=>{
  assert.equal(lean.write(),cases);
  console.log("Source/projected observations agreed in "+cases+" offline cases; emitted Lean oracles.");
})
  .catch(error=>{console.error(error);process.exitCode=1;});
