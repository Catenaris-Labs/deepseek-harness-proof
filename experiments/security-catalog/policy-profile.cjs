// Inventory named registration references in pinned package src files and the
// packages explicitly mounted by the stock web profile. Dynamic plugin loading
// and computed property names are outside this static inventory.
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const {execFileSync}=require("node:child_process"), {createRequire}=require("node:module");
module.exports=function profile(compiler,root) {
  const {ts,parse}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,root);
  const official=file("util/official-bundles/src/bundles.ts");
  const names=["PROFILE_TEMPLATES","OPTIONAL_BUNDLES"];
  const catalog=load(declarations(official,names),"({"+names.join(",")+"})");
  const bundles=catalog.PROFILE_TEMPLATES.web.bundles;
  const read=p=>fs.readFileSync(path.join(root,p),"utf8");
  const candidates=execFileSync("git",["-C",root,"grep","-l","-z","-w","registerPolicy","--","packages"])
    .toString().split("\0").filter(p=>p.includes("/src/") && /\.[cm]?[jt]sx?$/.test(p));
  const registrations=[];
  for(const name of candidates){
    const src=parse(read(name));
    function visit(n){
      if((ts.isIdentifier(n)||ts.isStringLiteral(n))&&n.text==="registerPolicy"){
        const parent=n.parent;
        if(ts.isMethodDeclaration(parent)&&parent.name===n) {
          assert.equal(name,"packages/api/remote-access/src/index.ts");return;
        }
        // Flag new named references (e.g. aliases or destructuring) for review.
        assert.ok(ts.isPropertyAccessExpression(parent)&&parent.name===n,name);
        const call=parent.parent;
        assert.ok(ts.isCallExpression(call)&&call.expression===parent,name);
        assert.ok(ts.isStringLiteral(call.arguments[0]),name);
        let pkg=path.dirname(name);
        while(pkg!=="."&&!fs.existsSync(path.join(root,pkg,"package.json")))pkg=path.dirname(pkg);
        assert.notEqual(pkg,".");
        registrations.push([JSON.parse(read(path.join(pkg,"package.json"))).name,call.arguments[0].text]);
      }
      ts.forEachChild(n,visit);
    }
    visit(src);
  }
  assert.deepEqual(registrations,[["@deepseek-ai/dsh-experimental-liveshare","share-viewer"]]);
  const req=createRequire(path.join(root,"packages/boot/config-editor/package.json"));
  const yaml=process.env.DSH_YAML_ROOT||"yaml";
  assert.equal(req(path.join(yaml,"package.json")).version,"2.9.0");
  const mounts=new Set();
  function visitRows(x){
    if(Array.isArray(x))x.forEach(visitRows);
    else if(x!==null&&typeof x==="object"){
      if(typeof x.name==="string")mounts.add(x.name);
      Object.values(x).forEach(visitRows);
    }
  }
  for(const layer of bundles){
    const dir="packages/bundle/"+layer.replace("@deepseek-ai/dsh-","");
    const pkg=JSON.parse(read(dir+"/package.json"));
    assert.equal(pkg.name,layer);
    for(const f of [].concat(pkg.dsh.bundle.patch)){
      const doc=req(yaml).parseDocument(read(path.join(dir,f)),{customTags:[{tag:"tag:yaml.org,2002:js",resolve:s=>s}]});
      assert.deepEqual(doc.errors,[]);visitRows(doc.toJS());
    }
  }
  const reachable=registrations.filter(([pkg])=>bundles.includes(pkg)||[...mounts].some(n=>n===pkg||n.startsWith(pkg+"/")));
  assert.ok(mounts.has("@deepseek-ai/dsh-api-remote-access"));
  assert.ok(catalog.OPTIONAL_BUNDLES.includes(registrations[0][0]));
  return {bundles,mounts,registrations,reachable};
};
