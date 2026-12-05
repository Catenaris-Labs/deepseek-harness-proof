const fs = require("node:fs");
const path = require("node:path");

module.exports = function fixtures(compiler,dsh) {
  const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
  function file(p) {
    return parse(fs.readFileSync(path.join(dsh,"packages",p),"utf8"));
  }
  function load(code, exportName, bindings = {}) {
    const js = ts.transpileModule(code, {compilerOptions:{target:ts.ScriptTarget.ES2022,
      module:ts.ModuleKind.CommonJS,experimentalDecorators:true}}).outputText;
    return Function("exports",...Object.keys(bindings),js+"\nreturn "+exportName)({},...Object.values(bindings));
  }
  function methods(tree, names, env) {
    return load("class Actual {"+names.map(n=>only(tree,m=>ts.isMethodDeclaration(m) && m.name.getText() === n).getText()).join("\n")+"}","Actual",env);
  }
  function declarations(tree,names) {
    return names.map(n=>{
      const node = tree.statements.find(s => ts.isClassDeclaration(s) && s.name?.text === n) ?? decl(tree,n);
      return (ts.isVariableDeclaration(node) ? "const " : "")+node.getText()+";";
    }).join("\n");
  }
  return {file,load,methods,declarations};
};
