const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, pi, out] = process.argv.slice(2);
const {ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler,pi);
function pinned(relative) {
  const key = "coding-agent/src/" + relative;
  const src = fs.readFileSync(path.join(pi,"packages",key));
  assert.equal(createHash("sha256").update(src).digest("hex"), require("./sources.json")["pi:packages/"+key]);
  return file(key);
}
const exprText = n => n.getText();
const method = (root,name) => only(root,n=>ts.isMethodDeclaration(n) && n.name.getText()===name);
const call = (root,name) => only(root,n=>ts.isCallExpression(n) && n.expression.getText()===name);
const tool = pinned("extensions/tool-search/tool.ts");
const definition = decl(tool,"createToolSearchToolDefinition");
const registration = pinned("extensions/tool-search/index.ts");
const install = call(registration,"pi.registerTool").arguments[0];
assert.equal(install.properties[0].expression.getText(),"createToolSearchToolDefinition({ tools: pi })");
const key = decl(tool,"TOOL_SEARCH_TOOL_NAME").initializer;
assert.equal(definition.body.statements[0].expression.properties[0].initializer.text,"TOOL_SEARCH_TOOL_NAME");
const search = decl(tool,"searchAndLoad");
const setter = call(search,"tools.setActiveTools");
assert.equal(setter.parent.parent.expression.getText(),"matches.length > 0");
const parts = setter.arguments[0].elements.map(n=>{
  assert.ok(ts.isSpreadElement(n));
  if(n.expression.getText()==="active") return "active";
  assert.equal(n.expression.getText(),"matches.map((match) => match.name)");
  return "hits";
});
const session = pinned("core/agent-session.ts");
const runner = pinned("core/extensions/runner.ts");
const loader = pinned("core/extensions/loader.ts");
const helper = decl(loader,"createExtensionAPI");
for (const [name,target] of [["getActiveTools","this.getActiveToolNames()"],["getAllTools","this.getAllTools()"],["setActiveTools","this.setActiveToolsByName(toolNames)"]]) {
  const api = method(helper,name);
  assert.equal(api.body.statements[0].getText(),"assertActive();");
  const delegate = call(api,"runtime."+name);
  assert.deepEqual(delegate.arguments.map(exprText),api.parameters.map(p=>p.name.text));
  only(method(runner,"bindCore"),n=>ts.isBinaryExpression(n)&&n.getText()==="this.runtime."+name+" = actions."+name);
  const actions=call(method(session,"_bindExtensionCore"),"runner.bindCore").arguments[0];
  assert.equal(actions.properties.find(p=>p.name.text===name).initializer.body.getText(),target);
}
const bind = call(method(session,"_buildRuntime"),"this._bindExtensionCore");
assert.equal(bind.arguments[0].getText(),"this._extensionRunner");
const set = method(session,"setActiveToolsByName");
assert.equal(call(set,"this._setActiveTools").arguments[0].getText(),"toolNames");
const apply = method(session,"_setActiveTools");
assert.equal(apply.body.statements[0].declarationList.declarations[0].initializer.getText(),"this._applyToolLoadout(toolNames)");
const array = method(session,"_applyToolLoadout").body.statements;
assert.equal(array.at(-2).getText(),"this.agent.state.tools = declared;");
assert.equal(array.at(-1).getText(),"return declared;");
// Read the exposure from each definition returned by the stock factory.
const base = decl(pinned("core/tools/index.ts"),"createAllToolDefinitions");
const properties = base.body.statements.at(-1).expression.properties;
const defaultExposure = method(session,"_getToolExposure").body.statements[0].expression;
assert.equal(defaultExposure.left.getText(),"this._toolDefinitions.get(name)?.definition.exposure");
assert.equal(defaultExposure.operatorToken.kind,ts.SyntaxKind.QuestionQuestionToken);
assert.ok(ts.isStringLiteral(defaultExposure.right));
const exposureRows = properties.map(property=>{
  const key=property.name.text;
  const src=pinned("core/tools/"+key+".ts");
  const returned=decl(src,property.initializer.expression.text).body.statements.at(-1).expression;
  let object=returned;
  if(ts.isCallExpression(returned)){
    assert.equal(returned.expression.text,"createShellToolDefinition");
    object=decl(pinned("core/tools/bash.ts"),"createShellToolDefinition").body.statements.at(-1).expression;
  }
  assert.ok(ts.isObjectLiteralExpression(object));
  const from=key==="powershell"?"bash":key;
  for(const prop of object.properties) {
    if(ts.isSpreadAssignment(prop)) {
      const render=pinned("core/tools/renderers/"+from+".ts");
      let entries;
      if(from==="bash"){
        assert.equal(prop.expression.getText(),"createShellRenderers(config.prompt)");
        entries=decl(render,"createShellRenderers").body.statements.at(-1).expression;
      } else {
        assert.equal(prop.expression.text,from+"Renderers");
        entries=decl(render,prop.expression.text).initializer;
      }
      assert.deepEqual(entries.properties.map(p=>p.name?.text).sort(),["renderCall","renderResult"]);
    } else assert.ok(prop.name && !ts.isComputedPropertyName(prop.name));
  }
  assert.ok(!object.properties.some(p=>p.name?.text==="defaultActive"));
  const explicit=object.properties.find(p=>p.name?.text==="exposure");
  if(explicit)assert.ok(ts.isStringLiteral(explicit.initializer));
  const level=explicit?.initializer.text ?? defaultExposure.right.text;
  return "("+JSON.stringify(key)+","+JSON.stringify(level)+")";
});
const runtime = decl(loader,"createExtensionRuntime");
const invalidate = only(runtime,n=>ts.isPropertyAssignment(n)&&n.name.text==="invalidate");
assert.equal(invalidate.initializer.body.statements[0].getText(),"if (state.staleMessage) return;");
const assign = invalidate.initializer.body.statements[1].expression;
assert.equal(assign.left.getText(),"state.staleMessage");
assert.equal(assign.right.operatorToken.kind,ts.SyntaxKind.QuestionQuestionToken);
assert.equal(assign.right.left.text,"message");
assert.ok(ts.isStringLiteral(assign.right.right) && assign.right.right.text.length>0);
fs.writeFileSync(path.join(out,"PiSearchGrantSource.lean"),[
  "namespace HarnessSecurity.PiSearchGrantSource",
  "def toolName : String := "+JSON.stringify(key.text),
  "def request (active hits : List String) := "+parts.join(" ++ "),
  "def stockExposure : List (String × String) := ["+exposureRows.join(",")+"]",
  "def defaultStale : String := "+JSON.stringify(assign.right.right.text),
  "end HarnessSecurity.PiSearchGrantSource",""].join("\n"));
