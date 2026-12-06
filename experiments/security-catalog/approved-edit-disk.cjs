// Three simultaneous-identity approvals use the same public call ID. Each
// destination starts with known UTF-8 bytes; no runtime receipt seeds Lean.
const assert = require("node:assert/strict");
const disk = require("node:fs/promises");
const path = require("node:path");
const backend = require("./approved-file-backend.cjs");
const str = JSON.stringify;
module.exports = async function editDisk(compiler,dsh,parent,variant) {
  const root = await disk.realpath(await disk.mkdtemp(path.join(parent,"edit-")));
  const files = ["first.txt","第二份.txt","third.txt"];
  const seeds = ["prefix foo\r\n","x x","𝔸!"];
  const args = [
    {file_path:files[0],old_string:"foo",new_string:"猫\n"},
    {file_path:files[1],old_string:"x",new_string:"Y",replace_all:variant!=="ambiguous"},
    {file_path:files[2],old_string:"𝔸",new_string:"",replace_all:false}
  ];
  const paths = files.map(f=>path.join(root,f));
  for(const [i,p] of paths.entries()) await disk.writeFile(p,seeds[i]);
  const {file,from,helpers,ctx,controller,execute,contents,receipts,preview} = backend(compiler,dsh,root,
    async (ev,t,exec,next)=>{
      assert.equal(ev,"fs/edit-intent");
      if (variant==="stale" && t.targetKey===paths[1]) return {version:"old"};
      return next();
    });
  from(file("fs/tool-fs/src/edit.ts"),["applyEditTool","parseEditArgs"],helpers).applyEditTool(ctx,controller);
  return {toolName:"edit",files,execute,contents,receipts,preview,
    args:i=>({...args[i]}),
    expectedError:i=>i===1 ? ({ambiguous:"FS_AMBIGUOUS_EDIT",stale:"FS_STALE_VERSION"})[variant] : undefined,
    dispose:()=>disk.rm(root,{recursive:true,force:true}),
    capture:i=>{
      const a=args[i];
      return "⟨"+[a.file_path,a.old_string,a.new_string].map(x=>str(x)).join(",")+","+
        (a.replace_all===undefined?"none":"some "+a.replace_all)+",none,none⟩";
    },
    definitions(scope) {
      const bytes=paths.reduceRight((rest,p,i)=>"if k = "+str(p)+" then some "+str(seeds[i])+".toUTF8 else "+rest,"none");
      const guard=variant==="stale"?"if t.key = "+str(paths[1])+' then some (some "old") else ':"";
      const prefix=str(root+path.sep);
      return ['private def '+scope+'bytes (k : String) : Option ByteArray := '+bytes,
        'private def '+scope+'run : ApprovedEdit.Run := ⟨"standard",(fun _ => some 0),'+
        '⟨(fun _ name => some ⟨'+prefix+' ++ name,'+prefix+' ++ name⟩),(fun _ t => '+guard+'some none)⟩,'+
        '⟨"workspace-write",'+str(root)+',none,none⟩,⟨true,"ask",false,false,false,"allowed-once",true⟩,[],'+
        '⟨(fun p => some ⟨p,p⟩),id,some,'+str(root)+',(fun p r => some (p.startsWith (r ++ '+str(path.sep)+')))⟩,'+
        '⟨(fun _ => some (.file "current")),(fun _ => none),(fun _ _ => none),true,true,"posix",true,false,true,true,true,false⟩,'+
        '⟨true,.ok,true⟩⟩'];
    },
    checkDisk(check,fx,rows) {
      for (const [i,p] of paths.entries()) {
        const dest=rows.find(([k])=>k===p);
        assert.ok(dest);
        const effects="("+fx+".filterMap (fun (_,e) => match e with | .put _ k text => "+
          "if k = "+str(p)+" then some text else none | .remove _ => none))";
        // Use JSON escaping for Lean string literals that contain newlines.
        check.observe("("+effects+".getLast?.getD "+str(seeds[i])+" == "+str(dest[1])+")",true);
      }
    }
  };
};
