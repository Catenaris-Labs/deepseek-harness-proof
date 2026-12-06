// Execute the pinned write tool and local backend against a fresh directory.
// The async context tags a successful hard link with the pipeline token which
// reached the body, independently of the file name and bytes read from disk.
const assert = require("node:assert/strict");
const disk = require("node:fs/promises");
const path = require("node:path");
const { literal } = require("./oracle.cjs");
const backend = require("./approved-file-backend.cjs");

module.exports = async function approvedWriteDisk(compiler, dsh, parent, occupied) {
  const files = ["first.txt", "第二份.txt", "third.txt"];
  const texts = ["alpha", "正文🙂", ""];
  const seed = "preexisting bytes";
  const root = await disk.realpath(await disk.mkdtemp(path.join(parent, "write-")));
  if (occupied) await disk.writeFile(path.join(root, files[1]), seed);
  const {file,from,helpers,ctx,controller,receipts,execute,contents} = backend(compiler,dsh,root,async ev=>{
    assert.equal(ev,"fs/write-intent");return {kind:"createIfAbsent"};
  });
  const apply = from(file("fs/tool-fs/src/write.ts"),["applyWriteTool","parseWriteArgs"],helpers);
  apply.applyWriteTool(ctx,controller);
  return {
    receipts, files, texts, occupied,
    dispose:()=>disk.rm(root,{recursive:true,force:true}),
    args:i=>({file_path:files[i],content:texts[i]}),
    execute, contents,
    // The fixture starts with three distinct relative names. Each received
    // request is issued once. Duplicate gateway answers do not install again.
    definitions(scope) {
      const rootTerm = literal(root);
      const prefix = literal(root+path.sep);
      const existing = occupied ? 'if p = '+literal(path.join(root,files[1]))+' then some (.file "seed") else ' : '';
      return [
        'private def '+scope+'run : ApprovedWrite.Run := ⟨'+
          '(fun name => some ⟨'+prefix+' ++ name,'+prefix+' ++ name⟩),'+
          '⟨(fun p => some ⟨p,p⟩),id,some,'+rootTerm+',fun p r => some (p.startsWith (r ++ '+literal(path.sep)+'))⟩,'+
          'some ⟨"workspace-write",'+rootTerm+',none,none⟩,.create,'+
          '⟨(fun p => '+existing+'some .missing),fun _ => true,false,"posix",false⟩,⟨true,.ok,true⟩⟩',
      ];
    },
    seedRows: occupied ? [[path.join(root,files[1]),seed]] : [],
  };
};
