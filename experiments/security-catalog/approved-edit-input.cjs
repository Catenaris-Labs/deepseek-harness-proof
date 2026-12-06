const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const path = require("node:path");
const backend = require("./approved-file-backend.cjs");
module.exports = async (compiler,dsh,out,checks) => {
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const parse=load(declarations(file("fs/tool-fs/src/edit.ts"),["parseEditArgs"]),"parseEditArgs",{ToolArgsError:Error});
  for(const [file_path,old_string,new_string,replace_all] of [
    ["","x","y"],["\uFEFF\u00a0","x","y"],["f","","y"],["f","x","x"],["f","x",""],
    [" f ","\r\n","\n",true],["\u200b","🙂","猫",false]
  ]){
    const raw={file_path,old_string,new_string,replace_all};
    let parsed;
    try { parsed=parse(raw); } catch(error) { assert.ok(error instanceof Error); }
    const term="(⟨"+[file_path,old_string,new_string].map(x=>JSON.stringify(x)).join(",")+","+
      (replace_all===undefined?"none":"some "+replace_all)+",none,none⟩ : ApprovedEdit.Args)";
    const claim='(("evt",⟨1,⟨"a","s","edit","call",0,'+term+'⟩⟩) : ApprovedEdit.Claim)';
    checks.observe("ApprovedEdit.admissible "+claim,parsed!==undefined);
    if(parsed){
      const edited="(ApprovedEdit.literalEdit "+term+")";
      checks.observe("("+term+".path,"+edited+".oldText,"+edited+".newText,"+edited+".allMatches) == ("+
        [parsed.filePath,parsed.oldString,parsed.newString,parsed.replaceAll].map(x=>JSON.stringify(x)).join(",")+")",true);
    }
  }
  const dir = await fs.mkdtemp(path.join(out,"edit-input-"));
  const name = path.join(dir,"file");
  try {
    const {readForEdit} = backend(compiler,dsh,dir);
    // Place a CR/LF or half a surrogate pair at the JS slice boundary.
    for (const input of ["", "\uFEFF", "\uFEFF\uFEFFfoo", "a\rb", "a\r\nb\nc",
      "a\r\nb\r\nc\n", "🙂".repeat(2047)+"\r\n\n", "🙂".repeat(2047)+"x\r\n",
      "x".repeat(4095)+"🙂\r\n", "a\0b", [0xe0,0x80,0x80], [0xed,0xa0,0x80],
      [0xc2], [0xff], [0xf4,0x8f,0xbf,0xbf]]) {
      const validString = typeof input === "string";
      await fs.writeFile(name,Buffer.from(input));
      const source = validString ? "("+JSON.stringify(input)+").toUTF8" : "(ByteArray.mk #["+input.join(",")+"])";
      let value;
      try { value=await readForEdit(name,name); }
      catch(error) { assert.equal(error.code,"FS_NOT_TEXT"); }
      const term="(ApprovedEdit.decode "+source+").map (fun r => (r.text,r.crlf))";
      const result=value?"some ("+JSON.stringify(value.content)+","+(value.lineEndings==="CRLF")+")":"none";
      checks.observe("("+term+" == "+result+")",true);
    }
  } finally { await fs.rm(dir,{recursive:true,force:true}); }
};
