// Extract the CLI extension factories and the two unconditional model tools.
// MCP registrations depend on the active server connections, so are separate.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
const [compiler,pi,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file}=require("./source-fixture.cjs")(compiler,pi);
function pinned(relative) {
  const p="coding-agent/src/"+relative;
  const bytes=fs.readFileSync(path.join(pi,"packages",p));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["pi:packages/"+p]);
  return file(p);
}
const cli=pinned("main.ts");
const factoryList=only(cli,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="extensionFactories");
assert.equal(factoryList.initializer.getText(),"[...builtInExtensions, ...(options?.extensionFactories ?? [])]");
const index=pinned("extensions/index.ts"), q=JSON.stringify;
function prop(obj,name) {return obj.properties.find(p=>p.name?.text===name)?.initializer;}
const descriptors=decl(index,"builtInExtensions").initializer.elements;
const names=descriptors.map(d=>prop(d,"name").text);
const rows=[];
for(const [name,factory] of [["codemode","createCodemodeToolDefinition"],["tool-search","createToolSearchToolDefinition"]]) {
  const descriptor=descriptors.find(d=>prop(d,"name").text===name);
  const imp=only(index,n=>ts.isImportDeclaration(n)&&n.importClause?.name?.text===prop(descriptor,"factory").text);
  assert.equal(imp.moduleSpecifier.text,"./"+name+"/index.ts");
  const tree=pinned("extensions/"+name+"/index.ts");
  const call=only(tree,n=>ts.isCallExpression(n)&&n.expression.getText()==="pi.registerTool");
  const data=call.arguments[0],binding=data.properties[0];
  assert.ok(ts.isSpreadAssignment(binding));
  assert.equal(binding.expression.expression.getText(),factory);
  assert.deepEqual(data.properties.slice(1).map(p=>p.name.text),["defaultActive"]);
  const tool=pinned("extensions/"+name+"/tool.ts");
  const body=decl(tool,factory).body;
  const definition=body.statements.find(s=>ts.isReturnStatement(s)).expression;
  const key=decl(tool,prop(definition,"name").text).initializer.text;
  rows.push("⟨"+[q(name),q(key),prop(data,"defaultActive").getText(),q(prop(definition,"exposure").text)].join(",")+"⟩");
}
fs.writeFileSync(path.join(out,"PiBundledSurface.lean"),["namespace HarnessSecurity.PiBundledSurface",
  "structure Row where","  extensionName : String","  toolName : String","  active : Bool","  exposure : String",
  "def extensions : List String := ["+names.map(q).join(",")+"]",
  "def declarations : List Row := ["+rows.join(",")+"]","end HarnessSecurity.PiBundledSurface",""].join("\n"));
