// Exercise the restored source dispatcher and the unmodified stock editor.
// Only the filesystem boundary and the diff renderer are supplied by the fixture.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = async function compare({source, load, file, declarations, managerClass, root, env, loop, fixture, lines}) {
  const q = JSON.stringify;
  const document = [
    {type:"session",version:3,id:"stock-edit",cwd:"/session"},
    {type:"message",id:"tools",parentId:null,message:{
      role:"system",toolsAdded:[{name:"edit",description:"edit file"}],toolsRemoved:[],content:"",timestamp:0}},
  ].map(q).join("\n") + "\n";
  const filename = path.join(root,"stock-edit.jsonl");
  fs.writeFileSync(filename,document);
  const manager = managerClass.open(filename,root);
  lines.push("private def editParts := [" + q(document) + ".toList]");
  const names = ["read","bash","powershell","edit","write","grep","find","ls"];
  const diff = source("edit-diff","({applyEditsToNormalizedContent,normalizeToLF,applyReplacementsToOriginal})");
  const splitBom = load(declarations(file("coding-agent/src/utils/text.ts"),["splitBom"]),"splitBom");
  const Type = {
    String:()=>({type:"string"}),Array:items=>({type:"array",items}),
    Object:properties=>({type:"object",properties,required:Object.keys(properties)}),
  };
  for (const nested of [false,true]) for (const mode of ["ok","denied","missing","lookupError","accessError","readError","writeError"]) {
    const observed = [];
    const resolution = mode === "missing" ? "ENOENT" : mode === "lookupError" ? "EACCES" : undefined;
    const queue = source("file-mutation-queue","withFileMutationQueue",{resolve:path.resolve,realpath:async p => {
      observed.push(".realpath " + q(p));
      if (resolution) throw Object.assign(Error(resolution),{code:resolution});
      return "/canonical-key";
    }});
    const make = source("edit","createEditToolDefinition",{
      Type,editRenderers:{},constants:fs.constants,resolveToCwd:(p,dir)=>path.resolve(dir,p),
      withFileMutationQueue:queue,splitBom,...diff,generateEditDiff:()=>({}),
      fsAccess:async (p,flags)=>{
        assert.equal(flags,fs.constants.R_OK | fs.constants.W_OK);
        observed.push('.access '+q(p)+' ["R_OK","W_OK"]');
        if (mode==="accessError" || mode==="missing") throw Error("access failed");
      },
      fsReadFile:async p=>{
        observed.push(".readFile "+q(p));
        if (mode==="readError") throw Error("read failed");
        return Buffer.from("A");
      },
      fsWriteFile:async (p,data,encoding)=>{
        observed.push(".writeFile "+q(p)+" ["+Array.from(data,c=>c.charCodeAt(0)).join(",")+"] "+q(encoding));
        if (mode==="writeError") throw Error("write failed");
      },
    });
    const {s} = env(names.map((n,i)=>n==="edit"?make("/session"):fixture(n,i)),[]);
    s.sessionManager = manager;
    s._setActiveTools(["read","bash","edit","write"]);
    s._restoreToolsFromTranscript([]);
    assert.deepEqual(s.getActiveToolNames(),["edit"]);
    s._extensionRunner.createToolContext = ()=>({cwd:"/session"});
    const beforeToolCall = async ()=>({block:mode==="denied"});
    s._beforeToolCall = beforeToolCall;
    const args = {path:"note",edits:[{oldText:"A",newText:"B"}]};
    const signal = new AbortController().signal;
    if (nested) await s._executeNestedToolCall("parent","edit",args,{signal});
    else await loop.executeToolCalls({tools:s.agent.state.tools},{content:[{type:"toolCall",name:"edit",id:"slot",arguments:args}]},
      {toolExecution:"parallel",beforeToolCall},signal,async()=>{});
    const expectedCount = {ok:4,denied:0,missing:2,lookupError:1,accessError:2,readError:3,writeError:4};
    assert.equal(observed.length,expectedCount[mode]);
    const key = resolution ? ".failed true true true "+q(resolution) : '.canonical "/canonical-key"';
    const host = '({host with editArgs := fun _ => some ⟨"note",[⟨[65],[66]⟩]⟩, editHost := ⟨fun _ => '+key+
      ', fun k => k == '+q(resolution?"/session/note":"/canonical-key")+', fun _ => false, fun _ => '+
      (mode!=="accessError" && mode!=="missing")+', fun _ => '+(mode==="readError"?"none":"some ([],[65])")+
      ', id,true,'+(mode!=="writeError")+',id⟩})';
    const call = 'resume PiStockSession.builtinConfig sess [] (fun _ => false) PiToolDefaults.requested editParts true true .null (fun _ => "unused") 16 '+
      (nested?'.nested':'(.model .parallel)')+' ⟨"edit",0,'+q(nested?"parent/1":"slot")+'⟩ ⟨false,true,true,false,'+
      (mode==="denied")+',false⟩ ⟨fun _ x => some x,fun _ _ => some 1⟩ true '+host;
    lines.push('#guard ('+call+').map (PiEditNode.issued sess '+host+' true) == some ['+observed.join(",")+']');
  }
};
