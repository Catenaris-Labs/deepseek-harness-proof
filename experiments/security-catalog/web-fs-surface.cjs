// Project the stock tool-fs registration sequence, then instantiate each
// enabled plugin row from the same Web preset walker as WebPresetAuthority.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler,root,out] = process.argv.slice(2);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,root);
const pins=require("./sources.json");
function source(name) {
  const key="fs/tool-fs/src/"+name+".ts";
  assert.equal(createHash("sha256").update(fs.readFileSync(path.join(root,"packages",key))).digest("hex"),pins["dsh:packages/"+key]);
  return file(key);
}
const index=source("index");
const config=decl(index,"Config").initializer.arguments[0];
const apply=decl(index,"apply"), names=["read","readImage","write","edit","applyPatch"];
const defaults=Object.fromEntries(names.map(n=>{
  const d=config.properties.find(p=>p.name.text===n).initializer;
  assert.equal(d.expression.getText(),"z.boolean().default");
  assert.ok([ts.SyntaxKind.TrueKeyword,ts.SyntaxKind.FalseKeyword].includes(d.arguments[0].kind));
  return [n,d.arguments[0].kind===ts.SyntaxKind.TrueKeyword];
}));
const steps=[];
const helpers={};
const sandboxStub=class {escalationModes=[];};
function visit(n,conditions) {
  if(ts.isBlock(n)){for(const s of n.statements) visit(s,conditions);return;}
  if(ts.isIfStatement(n)){
    assert.equal(n.elseStatement,undefined);
    const fields=n.expression.getText().split(" || ").map(v=>{
      assert.ok(/^resolved\.[a-zA-Z]+$/.test(v)&&names.includes(v.slice(9)));
      return v.slice(9);
    });
    visit(n.thenStatement,[...conditions,fields.map(f=>"cfg."+f).join(" || ")]);return;
  }
  if(ts.isVariableStatement(n)){
    const init=n.declarationList.declarations[0].initializer.getText();
    assert.ok(["config as ResolvedConfig","new FsSandboxController(ctx)"].includes(init));return;
  }
  assert.ok(ts.isExpressionStatement(n)&&ts.isCallExpression(n.expression));
  const x=n.expression, callee=x.expression.getText();
  if(callee==="assertPositiveInteger")return;
  if(callee==="ctx.inject"){
    assert.equal(x.arguments[0].getText(),"['attachments']");
    visit(x.arguments[1].body,[...conditions,"mounted"]);return;
  }
  const unit=({applyReadTool:"read",applyReadImageTool:"read-image",applyWriteTool:"write",
    applyEditTool:"edit",applyApplyPatchTool:"apply-patch"})[callee];
  assert.ok(unit);
  const unitTree=source(unit);
  const helper=decl(unitTree,callee);
  const bindings={defineTool:definition=>definition,patchOutputSchema:{}};
  const needed=unit==="read-image"?["IMAGE_VALUE_SCHEMA",callee]:[callee];
  helpers[callee]=load(declarations(unitTree,needed),callee,bindings);
  const register=only(helper,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.tools.register");
  assert.strictEqual(register.parent.parent,helper.body);
  const def=register.arguments[0];assert.equal(def.expression.text,"defineTool");
  const value=def.arguments[0].properties.find(p=>p.name?.text==="name").initializer;
  assert.ok(ts.isStringLiteral(value));
  steps.push({callee,conditions,name:value.text});
}
visit(apply.body,[]);
const q=JSON.stringify, list=xs=>"["+xs.map(q).join(",")+"]";
const record=cfg=>"⟨"+names.map(k=>cfg[k]).join(",")+"⟩";
const rows=[];
require("./web-preset-rows.cjs")(root,out,row=>{
  if(row.provider!=="@deepseek-ai/dsh-tool-fs")return;
  assert.ok(Object.entries(row.config??{}).every(([k,v])=>names.includes(k)&&typeof v==="boolean"));
  rows.push({...row,options:{...defaults,...row.config}});
});
const guards=steps.map(s=>"  (if "+s.conditions.map(c=>"("+c+")").join(" && ")+" then ["+q(s.name)+"] else [])");
const sourceLines=["import WebPresetRows","namespace HarnessSecurity.WebFsSource","structure Options where",
  ...names.map(k=>"  "+k+" : Bool"),"def registrations (cfg : Options) (mounted : Bool) : List String :=",
  guards.join(" ++\n"),"def rows : List (WebPresetRows.Row × Options) := ["+
  rows.map(r=>"(⟨"+[q(r.preset),list(r.path),q(r.provider),"["+r.guards.join(",")+"]"].join(",")+"⟩,"+record(r.options)+")").join(",")+" ]",
  "end HarnessSecurity.WebFsSource",""];
fs.writeFileSync(path.join(out,"WebFsSource.lean"),sourceLines.join("\n"));
const checks=["import WebFsSurface","open HarnessSecurity.WebFsSource HarnessSecurity.WebFsSurface"];
const setup=load(declarations(index,["assertPositiveInteger","apply"]),"apply",{FsSandboxController:sandboxStub,...helpers});
function observe(options,mounted){
  const registered=[];
  const ctx={inject:(deps,cb)=>{assert.deepEqual(deps,["attachments"]);if(mounted)cb(ctx);},
    systemPrompt:{section(){},getSectionOrder:()=>0},
    tools:{register:definition=>{assert.equal(typeof definition.execute,"function");registered.push(definition.name);}}};
  setup(ctx,{readLimit:1,readMaxLineLength:1,readMaxBytes:1,readStreamMinSize:1,...options});
  return list(registered);
}
for(let flags=0;flags<(1<<names.length);flags++)for(const mounted of [false,true]){
  const cfg=Object.fromEntries(names.map((k,i)=>[k,Boolean(flags&(1<<i))]));
  checks.push("#guard registrations "+record(cfg)+" "+mounted+" == "+observe(cfg,mounted));
}
for(const row of rows)for(const mounted of [false,true]){
  assert.deepEqual(row.guards,[]); // All four current FS rows are unconditional.
  checks.push("#guard tools "+q(row.preset)+" false false "+mounted+" == "+observe(row.options,mounted));
}
fs.writeFileSync(path.join(out,"WebFsObservations.lean"),checks.join("\n")+"\n");
