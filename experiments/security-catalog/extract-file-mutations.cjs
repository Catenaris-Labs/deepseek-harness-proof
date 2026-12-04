// Read the stock declarations and the exact file-provider transfers.
const assert = require("node:assert/strict");
const path = require("node:path");
const {createRequire} = require("node:module");
module.exports = function({ts,decl,only,call,dsh,pinnedText,dshRoot,write,fixture}) {
  const local = dsh("fs/fs-local/src/index.ts");
  const sandbox = dsh("fs/fs-sandbox/src/index.ts");
  const tool = dsh("fs/tool-fs/src/edit.ts");
  const patch = dsh("fs/tool-fs/src/patch/execute.ts");
  const io = dsh("fs/fs-local/src/fsio.ts");
  const compact = n => n.getText().replace(/\s+/g,"");
  const args = (m,n) => call(m,n).arguments.map(compact);
  for (const [method,rest] of [["editText",["edit","expected","signal"]],
    ["patchText",["hunks","expected","signal"]],["deleteFile",["expected","signal"]]]) {
    assert.deepEqual(args(decl(sandbox,method),"super."+method),["awaitthis.checkedTarget(target,sandboxPolicy)",...rest]);
    assert.equal(args(decl(local,method),"this.withLock")[0],"target.targetKey");
  }
  assert.deepEqual(decl(sandbox,"moveFile").body.statements.map(compact),[
    "constcheckedSource=awaitthis.checkedTarget(source,sandboxPolicy)",
    "constcheckedDestination=awaitthis.checkedTarget(destination,sandboxPolicy)",
    "returnsuper.moveFile(checkedSource,checkedDestination,options,signal)"]);
  assert.deepEqual(args(tool,"sandbox.resolvePolicy"),["'edit'","args","exec"]);
  assert.deepEqual(args(tool,"ctx.fs.editText"),["target","{oldString:input.oldString,newString:input.newString,replaceAll:input.replaceAll}",
    "intent","exec.signal","sandboxPolicy"]);
  for(const name of ["patchText","moveFile","deleteFile","writeText"])
    assert.deepEqual(args(patch,"ctx.fs."+name).slice(-2),["exec.signal","policy"]);
  const move=decl(local,"moveFile");
  assert.deepEqual(args(move,"this.requireFile"),["source","options.expectedSource","'move'"]);
  assert.deepEqual(args(move,"this.writeTarget"),["destination","options.expectedDestination"]);
  assert.equal(args(move,"this.withLocks")[0],"[source.targetKey,destination.targetKey]");
  assert.deepEqual(args(move,"writeFileAtomic"),["destination.targetKey","content","sourceInfo.mode","undefined","this.internals",
    "{displayPath:destination.displayPath,createIfAbsent:options.expectedDestination?.kind==='createIfAbsent',existingDestination:existing!==null,}"]);
  assert.deepEqual(args(move,"removeFile"),["source.targetKey","source.displayPath","this.internals"]);
  assert.ok(call(move,"writeFileAtomic").end < call(move,"probe").pos && call(move,"probe").end < call(move,"removeFile").pos);
  for(const name of ["patchText","editText"]) assert.equal(args(decl(local,name),"writeFileAtomic")[0],"target.targetKey");
  assert.deepEqual(args(decl(local,"deleteFile"),"removeFile"),["target.targetKey","target.displayPath","this.internals"]);
  const recorder=dsh("deliverables/workspace-changes/src/index.ts");
  const hook=only(recorder,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0]?.text==="fs/edit-intent");
  assert.deepEqual(hook.arguments[1].body.statements.map(compact),["constintent=awaitnext()","awaitcapture(target,actor)","returnintent"]);
  assert.equal(args(tool,"ctx.waterfall").at(-1),"()=>undefined");
  dsh("fs/fs-patch/src/apply.ts");
  const sameKey=move.body.statements[0].expression.getText().replace("source.targetKey","src").replace("destination.targetKey","dst");
  const literal=decl(io,"applyLiteralEdit");
  const reject=only(literal,n=>ts.isIfStatement(n)&&compact(n.expression)==="!replaceAll&&replacements>1").expression.getText();
  const bundle="dsh:packages/bundle/";
  const req=createRequire(path.resolve(dshRoot,"packages/boot/config-editor/package.json"));
  const pkg=process.env.DSH_YAML_ROOT||"yaml";
  assert.equal(req(path.join(pkg,"package.json")).version,"2.9.0");
  function rows(p){
    const doc=req(pkg).parseDocument(pinnedText(bundle+p),{customTags:[{tag:"tag:yaml.org,2002:js",resolve:s=>s}]});
    assert.deepEqual(doc.errors,[]);return doc.toJS();
  }
  const base=rows("base/cordis.patch.yml").flatMap(p=>p.insert);
  const byId=(rows,id)=>{const hits=rows.filter(r=>r.id===id);assert.equal(hits.length,1);return hits[0]};
  assert.equal(byId(base,"fs-observation-policy").disabled,true);
  assert.equal(byId(base,"fs-sandbox").disabled,undefined);
  const patches=JSON.parse(pinnedText(bundle+"web-app/package.json")).dsh.bundle.patch;
  const main=rows("web-app/"+patches[0].slice(2));
  assert.equal(byId(main,"tool-fs").disabled,true);
  assert.equal(byId(main.flatMap(p=>p.insert??[]),"workspace-changes").disabled,undefined);
  const controlled=new Set(["fs-sandbox","fs-observation-policy"]);
  function checkMount(r){
    assert.ok(!controlled.has(r.id)&&![...controlled].some(k=>r.name==="@deepseek-ai/dsh-"+k));
    if(r.group && Array.isArray(r.config))r.config.forEach(checkMount);
  }
  for(const p of main){checkMount(p);(p.insert??[]).forEach(checkMount)}
  const profiles=[],configs={};
  // The Config name is shared with a type; look up the actual defaulting calls.
  const config=only(dsh("fs/tool-fs/src/index.ts"),n=>ts.isVariableDeclaration(n)&&n.name.getText()==="Config");
  const fields=config.initializer.arguments[0].properties;
  const defaultOf=name=>{const p=fields.find(n=>n.name?.text===name);assert.match(compact(p.initializer),/^z\.boolean\(\)\.default\((true|false)\)$/);return p.initializer.arguments[0].kind===ts.SyntaxKind.TrueKeyword};
  for(const p of patches.slice(1)) for(const row of rows("web-app/"+p.slice(2)).flatMap(x=>x.insert)){
    row.config.plugins.forEach(checkMount);
    const fs=byId(row.config.plugins,"tool-fs");
    assert.equal(fs.disabled,undefined);assert.equal(fs.name,"@deepseek-ai/dsh-tool-fs");
    configs[row.config.id]=fs.config;
    profiles.push([row.config.id,fs.config.edit??defaultOf("edit"),fs.config.applyPatch??defaultOf("applyPatch")]);
  }
  assert.deepEqual(profiles,[["standard",true,false],["ptc",true,false],["minimal",false,false],["cordis",true,false]]);
  fixture(JSON.stringify(configs));
  const enabled=profiles.filter(r=>r[1]).map(r=>"preset === "+JSON.stringify(r[0])).join(" || ");
  write([
    "function fmStockEdit(preset: string): boolean {return "+enabled+";}",
    "function fmSameKey(src: string,dst: string): boolean {return "+sameKey+";}",
    "function fmAmbiguous(replaceAll: boolean,replacements: number): boolean {return "+reject+";}"
  ].join("\n"));
};
