const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
module.exports=function(compiler,dsh){
  const {file,load}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
  const pins=require("./sources.json");
  return function native(name,exports,env={}){
    const raw=fs.readFileSync(path.join(dsh,"packages",name));assert.equal(createHash("sha256").update(raw).digest("hex"),pins["dsh:packages/"+name],name);
    const tree=file(name), body=tree.statements.filter(n=>!ts.isImportDeclaration(n)&&!ts.isExportDeclaration(n)).map(n=>n.getText()).join("\n");
    const mod=load(body,"exports",env);
    return Object.fromEntries(exports.split(",").map(k=>{assert.ok(Object.hasOwn(mod,k),name+" "+k);return [k,mod[k]];}));
  }
};
