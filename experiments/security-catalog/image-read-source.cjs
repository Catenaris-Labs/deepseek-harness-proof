const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
const [compiler,root,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file}=require("./source-fixture.cjs")(compiler,root);
function src(key) {
  const bytes=fs.readFileSync(path.join(root,"packages",key));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:packages/"+key]);
  return file(key);
}
const image=src("fs/tool-fs/src/read-image.ts");
const call=(tree,name)=>only(tree,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
const method=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
const compact=n=>n.getText().replace(/\s+/g,"");
const tool=method(decl(image,"applyReadImageTool"),"execute");
const pre=call(tool,"assertImageCapableRoute"), target=call(tool,"resolveRegularReadTarget");
const read=call(tool,"ctx.fs.readBytes"),save=call(tool,"attachments.saveImage");
assert.ok(pre.pos<target.pos&&target.pos<read.pos&&read.pos<save.pos);
assert.deepEqual([pre,target].map(n=>n.arguments.map(compact)),Array(2).fill(["ctx","exec","args.file_path"]));
assert.deepEqual(read.arguments.map(compact),["target","exec.signal","byteCap"]);
const cap=decl(tool,"byteCap").initializer;
assert.equal(cap.expression.getText(),"Math.min");
assert.deepEqual(cap.arguments.map(compact),["attachments.imageLimits.maxImageBytes","attachments.imageLimits.maxMessageImageBytes"]);
assert.deepEqual(save.arguments[0].properties.map(compact),["data","mediaType","name:basename(target.displayPath)"]);
assert.equal(compact(decl(tool,"mediaType").initializer),"declared??sniffImageMediaType(data)");
const route=decl(image,"assertImageCapableRoute");
assert.equal(compact(decl(route,"routed").initializer),"exec.agent?.session.requestHeader()?.config");
assert.equal(compact(decl(route,"provider").initializer),"routed?.provider??exec.agent?.options.provider");
assert.equal(compact(decl(route,"model").initializer),"routed?.model??exec.agent?.options.model");
assert.deepEqual(call(route,"llm.resolveModelInfo").arguments.map(compact),["provider","model","exec.signal"]);
assert.equal(compact(route.body.statements.at(-1).expression),"active.inputModalities===undefined||!active.inputModalities.includes('image')");
const rt=decl(src("fs/tool-fs/src/read-target.ts"),"resolveRegularReadTarget");
assert.deepEqual(call(rt,"ctx.fs.resolve").arguments.map(compact),["requestedPath","awaitsessionResolveOptions(ctx,exec)"]);
assert.deepEqual(call(rt,"ctx.fs.stat").arguments.map(compact),["target","exec.signal"]);
const local=src("fs/fs-local/src/index.ts");
assert.deepEqual(call(method(local,"resolve"),"resolveLocalTarget").arguments.map(compact),["opts?.cwd??this.config.cwd","expandHomePrefix(path)"]);
assert.deepEqual(call(method(local,"readBytes"),"readWholeBytes").arguments.map(compact),
  ["{displayPath:target.displayPath,targetKey:target.targetKey}","signal","maxBytes","this.internals"]);
const raw=decl(src("fs/fs-local/src/fsio.ts"),"readWholeBytes");
const open=call(raw,"createReadStream");
assert.deepEqual(open.arguments.map(compact),["target.targetKey","{end:maxBytes,...signal?{signal}:{},}"]);
assert.equal(compact(raw.body.statements[1].expression),"info.size>maxBytes");
assert.equal(compact(call(raw,"Buffer.concat")),"Buffer.concat(chunks,bytes)");
const loop=only(raw,n=>ts.isForOfStatement(n));
assert.deepEqual(loop.statement.statements.map(n=>ts.isIfStatement(n)?compact(n.expression):compact(n)),[
  "bytes+=chunk.length","bytes>maxBytes","chunks.push(chunk)"]);
const types=decl(image,"IMAGE_EXTENSIONS").initializer.properties;
const sniff=decl(image,"sniffImageMediaType").body.statements;
function signature(node){
  if(ts.isBinaryExpression(node)){
    const op=new Map([[ts.SyntaxKind.BarBarToken," || "],[ts.SyntaxKind.AmpersandAmpersandToken," && "]]).get(node.operatorToken.kind);
    assert.ok(op);return "("+signature(node.left)+op+signature(node.right)+")";
  }
  assert.equal(node.arguments[0].text,"data");
  const offset=node.arguments[1].text, value=node.arguments[2];
  const bytes=node.expression.text==="matchesBytes"?
    decl(image,value.text).initializer.expression.elements.map(n=>Number(n.getText())):
    (assert.equal(node.expression.text,"matchesAscii"),Array.from(Buffer.from(value.text,"ascii")));
  return "(["+bytes.join(",")+"] : List UInt8).isPrefixOf (data.drop "+offset+")";
}
const q=JSON.stringify;
const rules=sniff.slice(0,-1).map((r,i)=>{
  assert.ok(ts.isIfStatement(r)&&ts.isReturnStatement(r.thenStatement));
  return "  "+(i===0?"if ":"else if ")+signature(r.expression)+" then some "+q(r.thenStatement.expression.text);
});
assert.equal(compact(sniff.at(-1)),"returnundefined");
fs.writeFileSync(path.join(out,"ImageReadSource.lean"),["namespace HarnessSecurity.ImageReadSource",
  "def types : List (String × String) := ["+types.map(p=>"("+q(p.name.text)+","+q(p.initializer.text)+")").join(",")+"]",
  "def sniff (data : List UInt8) : Option String :=", ...rules,"  else none",
  "def nextBytes (bytes count limit : Nat) : Option Nat := if bytes + count > limit then none else some (bytes + count)",
  "def cap (image message : Nat) := min image message","end HarnessSecurity.ImageReadSource",""].join("\n"));
