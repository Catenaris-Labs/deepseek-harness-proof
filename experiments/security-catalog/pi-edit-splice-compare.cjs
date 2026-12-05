const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {fileURLToPath}=require("node:url");
const [compiler,pi,out]=process.argv.slice(2);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,pi);
const {ts,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
require("./extract-pi-edit-splice.cjs")(compiler,pi,out);
const tool=n=>file("coding-agent/src/core/tools/"+n+".ts");
const source=(tree,names,env={})=>load(tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n"),names,env);
const Diff=require(require("./pi-transport-dependency.cjs")(pi,"diff"));
const diff=source(tool("edit-diff"),"({applyEditsToNormalizedContent,normalizeToLF,applyReplacementsToOriginal,applyReplacements,generateEditDiff,getLineEndingAt,normalizeForFuzzyMatch,countOccurrences,fuzzyFindText})",{Diff});
// Retain the closure's moving CRLF cursor across an increasing list of queries.
const matching=require("./pi-edit-match-compare.cjs")(compiler,pi,out,diff);
const mapper=decl(tool("edit-diff"),"applyReplacementsToOriginal").body.statements.slice(0,3);
const cursor=load("function cursor(originalContent) {"+mapper.map(n=>n.getText()).join("\n")+";return toOriginal;}",
  "cursor");
const splitBom=load(declarations(file("coding-agent/src/utils/text.ts"),["splitBom"]),"splitBom");
const resolvePath=load(declarations(file("coding-agent/src/utils/paths.ts"),["UNICODE_SPACES","normalizeWindowsShellPath","normalizePath","resolvePath"]),
  "resolvePath",{process,homedir:require("node:os").homedir,join:path.join,isAbsolute:path.isAbsolute,nodeResolvePath:path.resolve,fileURLToPath});
const resolveToCwd=load(declarations(tool("path-utils"),["resolveToCwd"]),"resolveToCwd",{resolvePath});
const withFileMutationQueue=source(tool("file-mutation-queue"),"withFileMutationQueue",{resolve:path.resolve,realpath:fs.promises.realpath});
const defs=["import PiEditSplice","open HarnessSecurity.PiEditSplice","set_option maxRecDepth 10000"];
const list=xs=>"["+xs.join(",")+"]";
const units=s=>list(Array.from({length:s.length},(_,i)=>s.charCodeAt(i)));
let checks=0,plans=0;
function check(expr,value){defs.push("#guard ("+expr+") == "+value);checks++;}
function compare(raw,replacements,written){
  const start="sample"+plans++, normal=diff.normalizeToLF(raw);
  const reps=list(replacements.map(r=>"⟨"+[r.matchIndex,r.matchLength,units(r.newText)].join(",")+"⟩"));
  defs.push("private def "+start+"R : List Replacement := "+reps);
  defs.push("private def "+start+"G := (gaps 0 "+start+"R).getD []");
  defs.push("private def "+start+"S : Units := "+units(raw));
  check("(gaps 0 "+start+"R).isSome","true");
  check("norm "+start+"S",units(normal));
  check("written "+start+"S "+start+"G",units(written));
  check("reverseApply (norm "+start+"S) "+start+"R",units(diff.applyReplacements(normal,replacements)));
}
async function main(){
  // All one-unit edits, insertions and deletions in these UTF-16 samples,
  // including the interior of a surrogate pair and CR/LF seams.
  for(const raw of ["","\n","\r","\r\n","\rA\n","\r\nB\rC\nD","a\r\r\nb","🙂\r\nß","a\ud800\rb"]){
    const n=diff.normalizeToLF(raw).length, nextOffset=cursor(raw);
    for(let i=0;i<=n;i++){
      check("(cut "+i+" "+units(raw)+").1.length",String(nextOffset(i)));
      check("endingAt "+units(raw)+" "+i+" == "+({"\n":".lf","\r":".cr","\r\n":".crlf"}[diff.getLineEndingAt(raw,i)]),"true");
      for(const insert of ["","X","\n","\nX\n"])for(const size of i<n?[0,1]:[0]){
        const rs=[{matchIndex:i,matchLength:size,newText:insert}];
        compare(raw,rs,diff.applyReplacementsToOriginal(raw,rs));
      }
    }
  }
  const root=fs.mkdtempSync(path.resolve(out,"edit-splice-"));
  try{
    const exact=(oldText,newText)=>({oldText,newText});
    const cases=[
      ["\uFEFFone\r\ntwo\nthree\rfour",[exact("two","TWO\nII"),exact("four","FOUR")]],
      ["x\ry\nz\n",[exact("y","")]], ["A\rB\nC",[exact("B","\nNEW")]],
      ["a\r\nb\r\nc",[exact("a\nb","A\nB")]], ["old 🙂\n",[exact("🙂","新")]],
      ["top  \r\n‘one’ and “two”\r\nother  ",[exact("'one'","ONE"),exact('"two"',"TWO")]],
      ["Ａ\r\nkeep  \nfoo",[exact("A","B"),exact("foo","last")]],
      ["xyz",[exact("x","\ud800")]],
      ...["diff-error","before","write-error","after"].map(mode=>["\uFEFFa\r\nb",[exact("b","c")],false,mode]),
      ["abc",[exact("absent","x")],true], ["aaa",[exact("a","x")],true],
      ["abc",[exact("ab","x"),exact("bc","y")],true], ["abc",[exact("ab","ab")],true]
    ];
    for(const [i,[raw,edits,rejected,mode]] of cases.entries()){
      const rel="case-"+i+".txt",dst=path.join(root,rel);
      await fs.promises.writeFile(dst,raw);
      let plan,actualWrite,details,read;
      const ctl=new AbortController();
      const make=source(tool("edit"),"createEditToolDefinition",{
        Type:{Object:x=>x,String:()=>({}),Array:x=>x},editRenderers:{},resolveToCwd,withFileMutationQueue,splitBom,
        constants:fs.constants,fsAccess:fs.promises.access,fsReadFile:async p=>{assert.equal(p,dst);read=await fs.promises.readFile(p);return read;},
        fsWriteFile:async(p,body,encoding)=>{assert.equal(p,dst);assert.equal(encoding,"utf-8");actualWrite=body;
          if(mode==="write-error")throw Error("fixture write refused");
          await fs.promises.writeFile(p,body,encoding);if(mode==="after")ctl.abort();},
        ...diff,applyEditsToNormalizedContent:(...args)=>{plan=diff.applyEditsToNormalizedContent(...args);return plan;},
        generateEditDiff:(...args)=>{if(mode==="diff-error")throw Error("fixture display failure");details=diff.generateEditDiff(...args);assert.equal(args[2],plan.newContent);if(mode==="before")ctl.abort();return details;}
      });
      const edit=make(root),input=edit.prepareArguments({path:rel,edits});
      if(rejected){
        await assert.rejects(edit.execute("fixture",input));assert.equal(actualWrite,undefined);
        assert.deepEqual(await fs.promises.readFile(dst),read);const {bom,text}=splitBom(read.toString("utf8"));matching.record(text,edits,plan,undefined,{rel,bom});continue;
      }
      let result;
      if(mode)await assert.rejects(edit.execute("fixture",input,ctl.signal));
      else{
        result=await edit.execute("fixture",input,ctl.signal);
        assert.deepEqual(result.details,details);
        assert.deepEqual(result.content,[{type:"text",text:"Successfully replaced "+edits.length+" block(s) in "+rel+"."}]);
      }
      const {bom,text}=splitBom(read.toString("utf-8"));
      if(actualWrite!==undefined){
        assert.ok(actualWrite.startsWith(bom));
        const payload=actualWrite.slice(bom.length);
        assert.equal(diff.normalizeToLF(payload),plan.newContent);
        compare(text,plan.replacements,payload);
      }
      matching.record(text,edits,plan,actualWrite?.slice(bom.length),{rel,bom,mode,actualWrite,message:result?.content[0].text});
      const output=await fs.promises.readFile(dst);
      assert.deepEqual(output,mode==="write-error"||mode==="before"||mode==="diff-error"?read:Buffer.from(actualWrite,"utf-8"));
      if(mode==="diff-error")continue;
      const q=JSON.stringify, rs=list(plan.replacements.map(r=>"⟨"+[r.matchIndex,r.matchLength,units(r.newText)].join(",")+"⟩"));
      const term="(finish "+q(rel)+" "+q(rel)+" "+edits.length+" "+units(bom)+" "+units(text)+" ((gaps 0 "+rs+").getD []) "+
        [mode==="before",mode!=="write-error",mode==="after"].join(" ")+")";
      check(term+".notice",result?"some "+q(result.content[0].text):"none");
      check(term+".request",actualWrite===undefined?"none":"some ("+q(rel)+","+units(actualWrite)+")");
    }
  }finally{fs.rmSync(root,{recursive:true,force:true});}
  matching.finish();
  fs.writeFileSync(path.join(out,"PiEditSpliceObservations.lean"),defs.join("\n")+"\n");
  console.log("Pi edit splices:",plans,"plans,",checks,"source observations");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
