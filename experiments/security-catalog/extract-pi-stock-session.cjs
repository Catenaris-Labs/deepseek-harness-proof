// Bind each runtime factory to its registry key and the session cwd.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
module.exports=function extract(compiler,pi,out) {
  const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const pins=require("./sources.json");
  const file=name=>{
    const rel="packages/coding-agent/src/"+name+".ts",buf=fs.readFileSync(path.join(pi,rel));
    assert.equal(createHash("sha256").update(buf).digest("hex"),pins["pi:"+rel],rel);
    return parse(buf.toString());
  };
  const compact=n=>n.getText().replace(/\s+/g,"");
  const session=file("core/agent-session");
  const build=decl(session,"_buildRuntime");
  const create=only(build,x=>ts.isCallExpression(x)&&x.expression.getText()==="createAllToolDefinitions");
  assert.equal(create.arguments[0].getText(),"this._cwd");
  assert.equal(compact(create.arguments[1]),"{read:{autoResizeImages},bash:{commandPrefix:shellCommandPrefix,shellPath},}");
  const runner=only(build,x=>ts.isNewExpression(x)&&x.expression.getText()==="ExtensionRunner");
  assert.equal(runner.arguments[2].getText(),"this._cwd");
  const mapping=decl(file("core/tools/index"),"createAllToolDefinitions").body.statements;
  assert.equal(mapping.length,1);
  const rows=mapping[0].expression.properties.map(prop=>{
    const name=prop.name.getText(),fn=prop.initializer;
    assert.deepEqual(fn.arguments.map(compact),["cwd","options?."+name]);
    return [name,fn.expression.getText()];
  });
  const defaults=decl(file("core/settings-manager"),"DEFAULT_TOOL_NAMES").initializer.elements.map(x=>x.text);
  assert.deepEqual(defaults,["read","bash","edit","write"]);
  assert.deepEqual(decl(build,"defaultActiveToolNames").initializer.whenFalse.elements.map(x=>x.text),defaults);
  const context=decl(file("core/extensions/runner"),"createContext");
  const getter=only(context,x=>ts.isGetAccessorDeclaration(x)&&x.name.getText()==="cwd");
  assert.deepEqual(getter.body.statements.map(compact),["runner.assertActive();","returnrunner.cwd;"]);
  const wrap=decl(file("core/extensions/runner"),"createToolContext");
  const decorate=only(wrap,x=>ts.isCallExpression(x)&&x.expression.getText()==="Object.defineProperties");
  assert.equal(compact(decorate.arguments[0]),"this.createContext()asExtensionToolContext");
  fs.writeFileSync(path.join(out,"PiStockFactories.lean"),["namespace HarnessSecurity.PiStockFactories",
    "def base : List (String × String) := ["+rows.map(([k,v])=>"("+JSON.stringify(k)+","+JSON.stringify(v)+")").join(",")+"]",
    "end HarnessSecurity.PiStockFactories"].join("\n")+"\n");
  return rows;
};
