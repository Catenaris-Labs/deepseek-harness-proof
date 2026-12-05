// Lower source argv literals and template parts, preserving ordered arguments.
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
module.exports=function extract(compiler,dsh,out){
  const {ts,decl,pinned,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file}=require("./source-fixture.cjs")(compiler,dsh);
  const profiles=file("sandbox/sandbox-local/src/profiles.ts"), roots=file("sandbox/sandbox/src/roots.ts");
  const pin=(tree,n,hash)=>pinned(decl(tree,n),hash);
  const bw=pin(profiles,"bwrapProfileArgs","46cc28fe2b40439c4b76d41d0917c3747686103849d29a08e99c8cff6a51dfd5");
  const ll=pin(profiles,"landlockProfileArgs","a5564e50742bebfac3b8256e088b4ec10a9a5d27e961143404463e9726b77e68");
  const seat=pin(profiles,"seatbeltProfileArgs","9938e6bf7ddf109800c20399f22389c09d01eb1705c03c1205682be665d5d777");
  pin(profiles,"sbplString","d504196c1ce2068adec872ff241e16f20a2b05f13d1ca6b077f331a9eae65b66");
  pin(roots,"workspaceWritableRoots","9d67db972961f3ab7cc37e92c36f93d436c4cad076003185180a5bf05de924d0");
  pin(roots,"writableRoots","ca79b48fc08b7d94f8898bde78a64cec46879a8b5e2663cb89d0b432ab1a1e4e");
  const win=pin(file("sandbox/sandbox-local/src/index.ts"),"windowsAclRunnerArgv","2f5f96159d2a508e126c9ab2bd97d243b63ab970b01c9875425ffd3e839f2299");
  const q=JSON.stringify;
  const lit=n=>{assert.ok(ts.isStringLiteral(n));return q(n.text);};
  const array=(xs,f=lit)=>"["+xs.map(f).join(",")+"]";
  const init=(node,name)=>decl(node,name).initializer.elements;
  const push=(node,arg)=>only(node,n=>ts.isCallExpression(n)&&n.expression.getText().endsWith(".push")&&n.arguments[0]?.text===arg).arguments;
  const templ=(node,value)=>{assert.equal(node.templateSpans.length,1);return "("+q(node.head.text)+" ++ "+value+" ++ "+q(node.templateSpans[0].literal.text)+")";};
  const sb=init(seat,"forms");
  const sub=only(seat,n=>ts.isTemplateExpression(n)&&n.head.text==="(subpath ");
  const group=only(seat,n=>ts.isTemplateExpression(n)&&n.head.text==="(allow file-write* ");
  const ro=only(ll,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="readOnly").initializer.elements;
  const bindings=push(bw,"--bind");
  assert.deepEqual(bindings.slice(1).map(n=>n.getText()),["root","root"]);
  const winRows=[...win.body.statements].map(s=>ts.isIfStatement(s)?s.thenStatement.statements[0]:s)
    .filter(ts.isReturnStatement).map(s=>s.expression.elements);
  const env={"policy.workspaceRoot":"root","tmpdir()":"temp","temp.dir":"temp","policy.mode":"mode",
    "workspaceWriteSid(policy.workspaceRoot)":"wsid","temp.writeSid":"tsid"};
  const winArgs=xs=>{assert.equal(xs[0].getText(),"...this.windowsAclRunnerInvocation()");return array(xs.slice(1),n=>{
    if(ts.isStringLiteral(n))return lit(n);
    assert.ok(Object.hasOwn(env,n.getText()));return env[n.getText()];
  });};
  const src=["namespace HarnessSecurity.ShellProfileData",
    "def bwrapBase : List String := "+array(init(bw,"args")),
    "def bwrapTemp : List String := "+array(push(bw,"--tmpfs")),
    "def bindRoot (root : String) := ["+lit(bindings[0])+",root,root]",
    "def landRead : List String := "+array(ro),"def landAlways : List String := "+array(init(ll,"readWrite")),
    "def landTemp := "+lit(push(ll,"/tmp")[0]),
    "def seatBase (quote : String → String) := ["+sb.slice(0,-1).map(lit).join(",")+","+
      templ(sb.at(-1),"quote "+lit(sb.at(-1).templateSpans[0].expression.arguments[0]))+"]",
    "def subpath (quoted : String) := "+templ(sub,"quoted"),
    "def seatWrite (subpaths : String) := "+templ(group,"subpaths"),
    "def seatFlag := "+lit(seat.body.statements.at(-1).expression.elements[0]),
    "def winBasic (root temp mode : String) := "+winArgs(winRows[0]),
    "def winGrant (root temp mode wsid tsid : String) := "+winArgs(winRows[1]),
    "end HarnessSecurity.ShellProfileData",""];
  fs.writeFileSync(path.join(out,"ShellProfileData.lean"),src.join("\n"));
};
