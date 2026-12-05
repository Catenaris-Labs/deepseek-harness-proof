const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");

module.exports = function extract(compiler, pi, out) {
  const {ts,parse,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const pins = require("./sources.json");
  function pinned(file) {
    const contents = fs.readFileSync(path.join(pi,file));
    assert.equal(createHash("sha256").update(contents).digest("hex"),pins["pi:"+file],file);
    return contents.toString();
  }
  const base = "packages/coding-agent/src/";
  const tree = name => parse(pinned(base+name+".ts"));
  const sm = tree("core/session-manager"), ex = tree("core/session-export"), html = tree("core/export-html/index");
  const ui = tree("modes/interactive/interactive-mode"), agent = tree("core/agent-session");
  const call = (node,name) => only(node,n=>ts.isCallExpression(n) && n.expression.getText()===name);
  const args = node => node.arguments.map(n=>n.getText());
  const view = decl(html,"exportSessionToHtml");
  assert.deepEqual(args(call(decl(agent,"exportToJsonl"),"exportSessionToJsonl")),["this.sessionManager","outputPath"]);
  assert.deepEqual(args(call(decl(ex,"exportSessionToJsonl"),"writeFileSync")),["filePath","serializeSessionBranch(sessionManager, createTrailingEntries)"]);
  assert.deepEqual(args(call(view,"writeFileSync")),["outputPath","html",'"utf8"']);
  assert.equal(decl(view,"entries").initializer.getText(),"sm.getEntries()");
  const data = decl(view,"sessionData").initializer;
  assert.deepEqual(data.properties.map(n=>n.name.text),["header","entries","leafId","systemPrompt","tools","renderedTools"]);
  assert.equal(data.properties[0].initializer.getText(),"sm.getHeader()");
  assert.equal(data.properties[2].initializer.getText(),"sm.getLeafId()");
  const fields = data.properties[4].initializer.arguments[0].body.expression.properties.map(n=>{
    assert.equal(n.initializer.getText(),"t."+n.name.text);return n.name.text;
  });
  const pack = decl(decl(html,"generateHtml"),"sessionDataBase64").initializer;
  assert.equal(pack.getText(),'Buffer.from(JSON.stringify(sessionData)).toString("base64")');
  assert.ok(pinned(base+"core/export-html/template.html").includes('<script id="session-data" type="application/json">{{SESSION_DATA}}</script>'));
  const branch = decl(ex,"serializeSessionBranch");
  assert.equal(call(branch,"sessionManager.getBranch").arguments.length,0);
  const loop = only(branch,ts.isForOfStatement);
  assert.equal(args(call(loop,"entries.push"))[0],"{ ...entry, parentId }");
  assert.equal(loop.statement.statements[1].getText(),"parentId = entry.id;");
  const values = new Map([['"session"','toJson "session"'],["CURRENT_SESSION_VERSION","toJson version"],
    ["sessionManager.getSessionId()","toJson id"],["timestamp","toJson stamp"],["sessionManager.getCwd()","toJson cwd"]]);
  const header = decl(branch,"header").initializer.properties.map(prop=>{
    const value = values.get(prop.initializer?.getText() ?? prop.name.text);
    assert.ok(value,"unknown export header field: "+prop.getText());
    return "("+JSON.stringify(prop.name.text)+","+value+")";
  });
  const makeHtml = decl(html,"generateHtml");
  assert.deepEqual(args(call(view,"generateHtml")),["sessionData","opts.themeName"]);
  const placements=[];
  let expression=makeHtml.body.statements.at(-1).expression;
  while(ts.isCallExpression(expression) && expression.expression.name?.text==="replace"){
    const [marker,thunk]=expression.arguments;
    assert.ok(ts.isArrowFunction(thunk));
    placements.unshift([marker.text,thunk.body.getText()]);
    expression=expression.expression.expression;
  }
  assert.equal(expression.getText(),"template");
  assert.deepEqual(placements,[["{{CSS}}","css"],["{{JS}}","templateJs"],["{{SESSION_DATA}}","sessionDataBase64"],
    ["{{MARKED_JS}}","markedJs"],["{{MARKED_CJK_FRIENDLY_JS}}","markedCjkFriendlyJs"],["{{HIGHLIGHT_JS}}","hljsJs"]]);
  const route = call(decl(ui,"handleExportCommand"),"outputPath?.endsWith");
  const conditions = [["peHeader","getHeader","this.fileEntries.find"],["peEntry","getEntries","this.fileEntries.filter"]].map(([fn,name,method])=>{
    const predicate = call(decl(sm,name),method).arguments[0].body;
    assert.equal(predicate.left.getText(),"e.type");
    return "function "+fn+"(kind: string): boolean { return kind "+predicate.operatorToken.getText()+" "+predicate.right.getText()+"; }";
  });
  fs.writeFileSync(path.join(out,"PiExportProgram.ts"),conditions.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"PiExportData.lean"),["import Lean.Data.Json","namespace HarnessSecurity.PiExportData","open Lean",
    "def header (version : Int) (id stamp cwd : String) := Json.mkObj ["+header.join(",")+"]",
    "def toolFields : List String := ["+fields.map(x=>JSON.stringify(x)).join(",")+"]",
    "def jsonlSuffix := "+args(route)[0],"end HarnessSecurity.PiExportData"].join("\n")+"\n");
};
