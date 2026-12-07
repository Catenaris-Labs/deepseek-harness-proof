// Use the SessionManager instances opened from the saved JSONL fixture files.
// The filesystem boundary records requests, leaving the actual write definition,
// queue, loadout restore, scheduler, argument validator and hooks in place.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = async function compare({compiler, pi, out, managers, root, loop, env, fixture}) {
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file, load, declarations} = require("./source-fixture.cjs")(compiler, pi);
  const q = JSON.stringify;
  const source = (name, symbol, bindings) => {
    const tree = file("coding-agent/src/core/tools/" + name + ".ts");
    return load(tree.statements.filter(n => !ts.isImportDeclaration(n)).map(n => n.getText()).join("\n"), symbol, bindings);
  };
  const realpaths = [];
  const queue = source("file-mutation-queue", "withFileMutationQueue", {resolve: path.resolve, realpath: async p => {realpaths.push(p);return p;}});
  const lines = ["import PiEditNode","import PiListAuthority", "open HarnessSecurity PiRestoredResources PiInvocation",
    'private def sess : PiStockSession.Session := ⟨"/session",fun f => (PiStockFactories.base.map Prod.snd).idxOf f,fun _ => 1⟩',
    'private def host : PiStockSession.Host := {',
    '  paths := ⟨false,"",id,(· ++ ·),fun _ => none,fun p => p.startsWith "/",String.intercalate "/",fun _ => "/session"⟩',
    '  readEnv := ⟨id,fun _ => false,fun _ => ⟨false,false,false,none,none,false,none,none⟩,fun _ => false⟩',
    '  readArgs := fun _ => ("",⟨true,false,true,false,false⟩), readAborted := false',
    '  writeArgs := fun _ => ⟨"note","text"⟩, queueKey := PiStockWrite.Resolution.canonical, turn := fun _ => true',
    '  io := ⟨fun _ => false,true,true⟩, editArgs := fun _ => none',
    '  editHost := ⟨PiStockWrite.Resolution.canonical,fun _ => false,fun _ => false,fun _ => false,fun _ => none,id,false,false,id⟩',
    '  command := fun _ => "", launch := ⟨"","","",false,false,false,false,false,"",[],""⟩, streamReady := false, contextLive := true }',
    'private def writes : Option PiStockSession.Outcome → Option (List PiStockWrite.Request)',
    '  | some .stopped => some []',
    '  | some (.stock .write _ rs) => some (rs.filterMap fun | .write op => some op | _ => none)',
    '  | _ => none',
  ];
  let checks = 0;
  for (const [leaf, manager] of managers) {
    const payload = fs.readFileSync(path.join(root, leaf + ".jsonl"), "utf8");
    lines.push("private def parts" + leaf + " := [" + q(payload.slice(0, 87)) + ".toList," + q(payload.slice(87)) + ".toList]");
    for (const nested of [false, true]) for (const veto of [false, true]) {
      realpaths.length=0;
      const requests = [];
      const make = source("write", "createWriteToolDefinition", {
        Type: {Object: properties => ({type:"object",properties,required:Object.keys(properties)}), String: () => ({type:"string"})},
        writeRenderers: {}, DEFAULT_MAX_BYTES: 0, dirname: path.dirname, withFileMutationQueue: queue,
        resolveToCwd: (p, dir) => path.resolve(dir, p),
        fsMkdir: async (dir, options) => {assert.deepEqual(options, {recursive:true});requests.push(".mkdir " + q(dir));},
        fsWriteFile: async (dest, data, encoding) => {requests.push(".write " + [dest,data,encoding].map(q).join(" "));},
      });
      const names = ["read", "bash", "powershell", "edit", "write", "grep", "find", "ls"];
      const definitions = names.map((name, i) => name === "write" ? make("/session") : fixture(name, i));
      const {s} = env(definitions, []);
      s.sessionManager = manager;
      s._setActiveTools(["read", "bash", "edit", "write"]);
      s._restoreToolsFromTranscript([]);
      s._extensionRunner.createToolContext = () => ({cwd:"/session"});
      const beforeToolCall = async () => ({block:veto});
      s._beforeToolCall = beforeToolCall;
      const signal = new AbortController().signal;
      const args = {path:"note",content:"text"};
      if (nested) {
        await s._executeNestedToolCall("parent", "write", args, {signal});
      } else {
        const call = {type:"toolCall", id:"slot", name:"write", arguments:args};
        await loop.executeToolCalls({tools:s.agent.state.tools}, {content:[call]}, {toolExecution:"parallel",beforeToolCall}, signal, async () => {});
      }
      const term = 'resume PiStockSession.builtinConfig sess [] (fun _ => false) PiToolDefaults.requested parts' + leaf +
        ' true true .null (fun _ => "unused") 16 ' + (nested ? '.nested' : '(.model .parallel)') +
        ' ⟨"write",0,' + q(nested ? "parent/1" : "slot") + '⟩ ⟨false,true,true,false,' + veto +
        ',false⟩ ⟨fun _ x => some x,fun _ _ => some 1⟩ true host';
      lines.push("#guard writes (" + term + ") == some [" + requests.join(",") + "]");
      assert.ok(realpaths.length<=1);
      lines.push("#guard ("+term+").bind (PiRestoredDispatch.writeKey sess host true) == "+
        (realpaths.length?"some "+q(realpaths[0]):"none"));
      assert.equal(requests.length, !veto && s.getActiveToolNames().includes("write") ? 2 : 0);
      checks++;
    }
  }
  // The base registry is larger than the initial loadout. Exercise a valid
  // system declaration for a builtin outside the four resource adapters.
  const filename = path.join(root, "extra-builtin.jsonl");
  const document = [
    {type:"session", version:3, id:"extra-builtin", cwd:"/session"},
    {type:"message", id:"declaration", parentId:null, message:{
      role:"system", toolsAdded:[{name:"ls",description:"directory list"}], toolsRemoved:[], content:"", timestamp:0}},
  ].map(q).join("\n") + "\n";
  fs.writeFileSync(filename,document);
  const manager = managers.values().next().value.constructor.open(filename,root);
  const names = ["read","bash","powershell","edit","write","grep","find","ls"];
  lines.push("private def lsParts := [" + q(document) + ".toList]",
    "private def otherDefinition : Option PiStockSession.Outcome → Option Nat",
    "  | some (.other e) => some e.tool.definition | _ => none");
  for (const nested of [false,true]) for (const veto of [false,true]) {
    const entries = [];
    const {s} = env(names.map((name,i) => fixture(name,i,{},entries)),[]);
    s.sessionManager = manager;
    s._setActiveTools(["read","bash","edit","write"]);
    s._restoreToolsFromTranscript([]);
    assert.deepEqual(s.getActiveToolNames(),["ls"]);
    const beforeToolCall = async () => ({block:veto});
    s._beforeToolCall = beforeToolCall;
    const signal = new AbortController().signal, args = {count:1};
    if (nested) await s._executeNestedToolCall("parent","ls",args,{signal});
    else await loop.executeToolCalls({tools:s.agent.state.tools},{content:[{type:"toolCall",name:"ls",arguments:args,id:"slot"}]},
      {toolExecution:"parallel",beforeToolCall},signal,async()=>{});
    assert.equal(entries.length,veto?0:1);
    const term = 'resume PiStockSession.builtinConfig sess [] (fun _ => false) PiToolDefaults.requested lsParts' +
      ' true true .null (fun _ => "unused") 16 ' + (nested ? '.nested' : '(.model .parallel)') +
      ' ⟨"ls",0,' + q(nested ? "parent/1" : "slot") + '⟩ ⟨false,true,true,false,' + veto +
      ',false⟩ ⟨fun _ x => some x,fun _ _ => some 1⟩ true host';
    lines.push("#guard otherDefinition (" + term + ") == " + (entries.length ? "some "+entries[0].token : "none"));
  }
  await require("./pi-restored-edit-compare.cjs")({source,load,file,declarations,managerClass:manager.constructor,root,env,loop,fixture,lines});
  await require("./pi-restored-dispatch-compare.cjs")({root,managers,lines,loop,env,fixture});
  const lsRel = "packages/coding-agent/src/core/tools/ls.ts";
  const lsBytes = fs.readFileSync(path.join(pi,lsRel));
  assert.equal(require("node:crypto").createHash("sha256").update(lsBytes).digest("hex"),
    require("./sources.json")["pi:"+lsRel]);
  const {decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const lsTree = file("coding-agent/src/core/tools/ls.ts");
  const defaults = decl(lsTree,"defaultLsOperations").initializer.properties;
  assert.deepEqual(defaults.map(prop=>[prop.name.getText(),prop.initializer.getText()]),
    [["exists","pathExists"],["stat","fsStat"],["readdir","fsReaddir"]]);
  const body = decl(lsTree,"createLsToolDefinition");
  assert.equal(decl(body,"ops").initializer.getText(),"options?.operations ?? defaultLsOperations");
  const limit = decl(body,"effectiveLimit").initializer.getText().replace(/\s+/g,"");
  assert.equal(limit,"Math.max(1,Math.floor(limit??DEFAULT_LIMIT))");
  const defaultLimit = Number(decl(lsTree,"DEFAULT_LIMIT").initializer.text);
  assert.equal(only(body,n=>ts.isCallExpression(n)&&n.expression.getText()==="nodePath.join").getText(),
    "nodePath.join(dirPath, entry)");
  let lsChecks=0;
  for (const nested of [false,true]) for (const mode of ["ok","path","missing","file","list-error","child-error","small","veto","shadow"]) {
    const captured=[];
    const directory="/session";
    const spelling=mode==="path"?"subdir":"";
    const selectedDir=path.resolve(directory,spelling||".");
    const show=(op,p)=>{captured.push("."+op+" "+q(p));};
    const make=source("ls","createLsToolDefinition",{
      Type:{Object:properties=>({type:"object",properties}),Optional:x=>x,String:()=>({type:"string"}),Number:()=>({type:"number"})},
      DEFAULT_MAX_BYTES:4096,lsRenderers:{},nodePath:path.posix,resolveToCwd:(p,cwd)=>path.resolve(cwd,p),
      truncateHead:content=>({content,truncated:false}),formatSize:String,
      pathExists:async p=>{show("access",p);return mode!=="missing";},
      fsStat:async p=>{show("stat",p);if(mode==="child-error"&&p.endsWith("/a"))throw Error("stat");
        return {isDirectory:()=>p===selectedDir&&mode!=="file"};},
      fsReaddir:async p=>{show("readdir",p);if(mode==="list-error")throw Error("readdir");return ["z","b","a"];},
    });
    const base=names.map((name,i)=>name==="ls"?make(directory):fixture(name,i));
    const extra=mode==="shadow"?[fixture("ls",99)]:[];
    const {s}=env(base,extra);
    s.sessionManager=manager;
    s._setActiveTools(["read","bash","edit","write"]);s._restoreToolsFromTranscript([]);
    s._extensionRunner.createToolContext=(id,signal)=>({cwd:directory,id,signal});
    const veto=mode==="veto",beforeToolCall=async()=>({block:veto});
    s._beforeToolCall=beforeToolCall;
    const signal=new AbortController().signal;
    const args=mode==="small"||mode==="child-error"?{limit:0.5}:mode==="shadow"?{count:1}:spelling?{path:spelling}:{};
    if(nested)await s._executeNestedToolCall("parent","ls",args,{signal});
    else await loop.executeToolCalls({tools:s.agent.state.tools},{content:[{type:"toolCall",name:"ls",arguments:args,id:"slot"}]},
      {toolExecution:"parallel",beforeToolCall},signal,async()=>{});
    if(mode==="ok")assert.equal(captured.length,6);
    const listing=mode==="list-error"?"none":'(some ["a","b","z"])';
    const io="⟨fun _ => "+(mode!=="missing")+",fun _ => "+(mode!=="file")+",fun _ => "+listing+
      ',fun d n => d ++ "/" ++ n,'+(mode==="child-error"?'fun _ p => p != "/session/a"':"fun _ _ => true")+"⟩";
    const paths='({host with paths := {host.paths with resolve := fun xs => if xs = ["/session","."] then "/session" else String.intercalate "/" xs}})';
    const term='PiListAuthority.fromFile PiStockSession.builtinConfig sess '+(extra.length?'[⟨"ls",99,1⟩]':'[]')+
      ' (fun _ => false) PiToolDefaults.requested lsParts true true .null (fun _ => "unused") 16 '+
      (nested?'.nested':'(.model .parallel)')+' ⟨"ls",0,'+q(nested?"parent/1":"slot")+'⟩ ⟨false,true,true,false,'+veto+
      ',false⟩ ⟨fun _ x => some x,fun _ _ => some 1⟩ true '+paths+' (fun _ => ⟨'+q(spelling)+','+(args.limit===undefined?defaultLimit:1)+'⟩) '+io+' false';
    lines.push("#guard ("+term+") == some ["+captured.join(",")+"]");lsChecks++;
  }
  fs.writeFileSync(path.join(out, "PiRestoredResourceObservations.lean"), lines.join("\n") + "\n");
  console.log("Pi restored model/nested write traces:", checks, "; additional builtin entry checks: 4; restored ls resource traces:",lsChecks);
};
