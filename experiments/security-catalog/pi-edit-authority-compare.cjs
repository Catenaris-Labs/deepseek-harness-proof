const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {fileURLToPath} = require("node:url");

module.exports = async function compare({compiler,out,file,load,declarations,loop,env}) {
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  const tool = name => file("coding-agent/src/core/tools/"+name+".ts");
  const source = (tree,expression,bindings={}) => load(tree.statements.filter(n=>!ts.isImportDeclaration(n))
    .map(n=>n.getText()).join("\n"),expression,bindings);
  const resolvePath = load(declarations(file("coding-agent/src/utils/paths.ts"),
    ["UNICODE_SPACES","normalizeWindowsShellPath","normalizePath","resolvePath"]),"resolvePath",
    {process,homedir:require("node:os").homedir,join:path.join,isAbsolute:path.isAbsolute,nodeResolvePath:path.resolve,fileURLToPath});
  const resolveToCwd = load(declarations(tool("path-utils"),["resolveToCwd"]),"resolveToCwd",{resolvePath});
  const splitBom = load(declarations(file("coding-agent/src/utils/text.ts"),["splitBom"]),"splitBom");
  const diff = source(tool("edit-diff"),"({applyEditsToNormalizedContent,normalizeToLF,applyReplacementsToOriginal})");
  const Type = {String:()=>({type:"string"}),Array:items=>({type:"array",items}),
    Object:properties=>({type:"object",properties,required:Object.keys(properties)})};
  const root=fs.mkdtempSync(path.join(out,"pi-edit-entry-"));
  const units=s=>"["+Array.from({length:s.length},(_,i)=>s.charCodeAt(i)).join(",")+"]";
  const q=JSON.stringify;
  const defs=["import PiEditAuthority","open HarnessSecurity PiEditAuthority PiInvocation",
    'private def cfg : Config := ⟨fun _ => false,false,fun _ => true,false,fun _ => false,fun _ => "direct"⟩',
    'private def paths : PiStockWrite.Paths := ⟨false,"",id,(· ++ ·),fun _ => none,fun s => s.startsWith "/",String.intercalate "/",id⟩'];
  const modes=["ok","inactive","deny","rewrite","invalid","emptyAfterHook","changeDuringAccess","cancelBeforeAccess",
    "accessError","cancelAfterAccess","readError","cancelAfterRead","missingMatch","diffError","cancelBeforeWrite","writeError","cancelAfterWrite"];
  let count=0;
  try {
    for(const nested of [false,true])for(const mode of modes){
      const ctl=new AbortController(), trace=[];
      let validated;
      const cwd=path.join(root,"factory"),context=path.join(root,"session");
      const dir=nested?context:cwd;
      await fs.promises.mkdir(dir,{recursive:true});
      const fileName=mode==="rewrite"?"changed.txt":"note.txt";
      const dest=path.join(dir,fileName);
      const raw="\ufeffold\r\nkeep",old=mode==="missingMatch"?"absent":"old";
      await fs.promises.writeFile(dest,raw);
      const show=p=>q(p.replace(root,"/work"));
      const withFileMutationQueue=source(tool("file-mutation-queue"),"withFileMutationQueue",{
        resolve:path.resolve,realpath:async p=>{
          assert.equal(p,dest);
          if(mode==="cancelBeforeAccess")ctl.abort();
          return fs.promises.realpath(p);
        }
      });
      const make=source(tool("edit"),"createEditToolDefinition",{
        Type,editRenderers:{},constants:fs.constants,resolveToCwd,withFileMutationQueue,splitBom,...diff,
        generateEditDiff:()=>{if(mode==="diffError")throw Error("diff");if(mode==="cancelBeforeWrite")ctl.abort();return {};},
        fsAccess:async(p,flags)=>{
          assert.equal(flags,fs.constants.R_OK|fs.constants.W_OK);
          trace.push(".access "+show(p));if(mode==="accessError")throw Error("access");
          await fs.promises.access(p,flags);
          if(mode==="changeDuringAccess"){
            validated.path="later.txt";
            validated.edits[0].newText="later";
          }
          if(mode==="cancelAfterAccess")ctl.abort();
        },
        fsReadFile:async p=>{
          trace.push(".read "+show(p));if(mode==="readError")throw Error("read");
          const buf=await fs.promises.readFile(p);if(mode==="cancelAfterRead")ctl.abort();return buf;
        },
        fsWriteFile:async(p,text,encoding)=>{
          trace.push(".write "+show(p)+" "+units(text));assert.equal(encoding,"utf-8");
          if(mode==="writeError")throw Error("write");
          await fs.promises.writeFile(p,text,encoding);if(mode==="cancelAfterWrite")ctl.abort();
        }
      });
      const {s}=env([make(cwd)],[]);
      const active=mode!=="inactive",tools=s._applyToolLoadout(active?["edit"]:[]);
      s._extensionRunner.createToolContext=()=>({cwd:nested?context:""});
      const hook=async({args})=>{
        validated=args;
        if(mode==="rewrite")args.path="@changed.txt";
        if(mode==="emptyAfterHook")args.edits=[];
        return {block:mode==="deny"};
      };
      s._beforeToolCall=hook;
      const args={path:"note.txt",edits:[{oldText:old,newText:"new"}]};
      if(mode==="invalid")delete args.path;
      const result=nested?await s._executeNestedToolCall("parent","edit",args,{signal:ctl.signal})
        :await loop.runToolCall({type:"toolCall",id:"e",name:"edit",arguments:args},
          {assistantMessage:{role:"assistant",content:[]},context:{tools,messages:[]},tools,signal:ctl.signal,beforeToolCall:hook});
      if(mode==="ok"||mode==="rewrite"||mode==="changeDuringAccess"){
        assert.equal(result.isError,false);
        assert.equal(await fs.promises.readFile(dest,"utf-8"),mode==="changeDuringAccess"?"\ufefflater\r\nkeep":"\ufeffnew\r\nkeep");
      } else assert.equal(result.isError,true);
      const names=active?'["edit"]':"[]";
      const origin=nested?"(.nested "+names+")":"(.model .direct [] "+names+")";
      const cancelled=["cancelBeforeAccess","cancelAfterAccess","cancelAfterRead","cancelBeforeWrite","cancelAfterWrite"].indexOf(mode);
      const edits=mode==="emptyAfterHook"?"[]":"[⟨"+units(old)+","+units("new")+"⟩]";
      const term="dispatched cfg [⟨\"edit\",1,1⟩] "+origin+' ⟨"edit",0,'+q(nested?"parent/1":"e")+'⟩ '+
        "⟨false,true,true,false,"+(mode==="deny")+",false⟩ ⟨fun _ x => some x,fun _ _ => "+(mode==="invalid"?"none":"some 1")+"⟩ "+
        "true 1 (fun _ => some ⟨"+q(mode==="rewrite"?"@changed.txt":"note.txt")+","+edits+"⟩) paths "+show(cwd)+" "+(nested?show(context):'""')+
        " ⟨PiStockWrite.Resolution.canonical, fun _ => true, "+(cancelled<0?"fun _ => false":"fun i => decide (i ≥ "+cancelled+")")+
        ", fun _ => "+(mode!=="accessError")+", fun _ => "+(mode==="readError"?"none":"some ("+units("\ufeff")+","+units(raw.slice(1))+")")+
        ", id,"+(mode!=="diffError")+","+(mode!=="writeError")+","+(mode==="changeDuringAccess"?"fun _ => [⟨"+units(old)+","+units("later")+"⟩]":"id")+"⟩";
      defs.push("#guard ("+term+") == ["+trace.join(",")+"]");count++;
    }
    fs.writeFileSync(path.join(out,"PiEditAuthorityObservations.lean"),defs.join("\n")+"\n");
    console.log("Pi selected stock edit file-request traces:",count);
  } finally { fs.rmSync(root,{recursive:true,force:true}); }
};
