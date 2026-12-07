const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, root, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const pins = require("./sources.json");

function source(name) {
  const key = "packages/attachment/attachment-local/src/" + name + ".ts";
  const bytes = fs.readFileSync(path.join(root, key));
  assert.equal(createHash("sha256").update(bytes).digest("hex"), pins["dsh:" + key]);
  return parse(bytes.toString());
}
const store = source("store"), api = source("index");
const compact = n => n.getText().replace(/\s+/g, "");
function call(tree, name, args) {
  const node = only(tree, n => ts.isCallExpression(n) && n.expression.getText() === name);
  if (args) assert.deepEqual(node.arguments.map(compact), args);
  return node;
}
const seq = (...parts) => parts.reduceRight((b, a) => "(.seq " + a + " " + b + ")");
const op = name => "(.issue ." + name + ")";
const fail = "(.pure .failed)";
const cleanup = seq(op("unlinkStage"), fail);
const save = decl(api, "saveImage");
assert.equal(save.body.statements.length, 2);
call(call(save, "this.compression.run"), "prepareImageFile", ["input","this.imageLimits","this.normalizationPolicy"]);
call(save.body.statements[1], "commitPreparedImageFile", ["this.root","prepared"]);
const constructor = only(api, n => ts.isConstructorDeclaration(n) && n.parent.name?.text === "LocalAttachmentStore");
call(constructor,"resolveDshHome",["config.dshHome"]);
const rootJoin = only(constructor,n=>ts.isBinaryExpression(n) && compact(n.left)==="this.root").right;
assert.equal(rootJoin.expression.getText(),"join");
assert.equal(compact(rootJoin.arguments[0]),"dshHome");
const roots = rootJoin.arguments.slice(1).map(n=>{assert.ok(ts.isStringLiteral(n));return n.text});
const target = call(decl(store,"normalizedImagePath"),"join",["root","'objects'","sha256.slice(0,2)","sha256"]);
const prefix = call(target,"sha256.slice",["0","2"]).arguments[1].text;
assert.equal(compact(decl(store,"ID_PATTERN").initializer),"/^sha256:([a-f0-9]{64})$/");
const inspected = decl(store,"inspectMetadata").body.statements;
assert.equal(compact(inspected[0].expression),"data.byteLength===0");
assert.equal(compact(inspected[2].expression),"detected.mediaType!==declaredMediaType");
const prepare = decl(store,"prepareImageFile"), commit = decl(store,"commitPreparedImageFile");
assert.equal(compact(prepare.body.statements[0].expression),"input.data.byteLength>limits.maxImageBytes");
call(prepare,"inspectMetadata",["input.data","input.mediaType","limits"]);
call(prepare,"normalizeImage",["input.data","detected","policy"]);
call(prepare,"digest",["normalized.data"]);
const record = prepare.body.statements.at(-1).expression.properties;
assert.equal(compact(record[0]),"data:normalized.data");
const ref = record[1].initializer.properties;
assert.equal(compact(ref[0]),'attachmentId:brandString<AttachmentId>(`sha256:${sha256}`)');
assert.equal(compact(ref.find(p=>p.name?.getText()==="bytes")),"bytes:normalized.data.byteLength");
assert.equal(compact(commit.body.statements[2].expression),"digest(normalized)!==sha256||normalized.byteLength!==prepared.ref.bytes");
call(commit,"publishImmutableObject",["root","normalizedImagePath(root,prepared.ref)","normalized","sha256"]);
const immutable = decl(store,"publishImmutableObject");
assert.equal(compact(only(immutable,n=>ts.isYieldExpression(n))),"yielddata");
assert.equal(compact(immutable.body.statements[1].expression),"staged.sha256!==sha256");
call(immutable.body.statements[1],"removeTemporary",["staged.path"]);
call(immutable,"publishStagedObject",["root","target","staged"]);
const stage = decl(store,"stageImmutableObject"), st = stage.body.statements;
const tmp = call(st[0],"join",["root","'tmp'"]).arguments[1].text;
call(st[1],"ensureDurableHome",["dirname(dirname(resolve(root)))"]);
call(st[2],"ensureDurableDirectory",["staging","boundary"]);
call(st[3],"join",["staging","randomUUID()"]);
const block = st.at(-1);
const body = block.tryBlock.statements;
const create = call(body[0],"open",["temporary","constants.O_CREAT|constants.O_EXCL|constants.O_WRONLY","0o600"]);
const loop = only(block.tryBlock,n=>ts.isForOfStatement(n));
call(loop,"handle.writeFile",["chunk"]);
call(loop,"hash.update",["chunk"]);
const flush = call(block.tryBlock,"handle.sync",[]), close = call(block.tryBlock,"handle.close",[]);
assert.ok(loop.end < flush.end && flush.end < close.end);
call(block.catchClause,"handle.close",[]);
call(block.catchClause,"removeTemporary",["temporary"]);
const staged = seq(op("home"),op("stagingDir"),
  "(.onError "+op("create")+" "+cleanup+")",
  "(.onError "+seq(op("write"),op("flush"),op("close"))+" "+seq("(.ignoreError "+op("close")+")",cleanup)+")");
const publish = decl(store,"publishStagedObject").body.statements.at(-1);
const [dir,link,unlink,chmod,stop,walk] = publish.tryBlock.statements;
assert.equal(publish.tryBlock.statements.length,6);
call(dir,"ensureDurableDirectory",["parent","staged.boundary"]);
call(link.tryBlock,"link",["staged.path","target"]);
assert.equal(compact(link.catchClause.block.statements[0].expression),"!(errorinstanceofError&&'code'inerror&&error.code==='EEXIST')");
assert.equal(compact(link.catchClause.block.statements[1].expression),"awaitdigestFile(target)!==staged.sha256");
call(unlink,"unlink",["staged.path"]);
const mode = call(chmod,"chmod",["target","0o400"]).arguments[1];
call(stop,"resolve",["root"]);
assert.equal(compact(walk.initializer),"letlevel=parent");
assert.equal(compact(walk.condition),"level!==stop");
assert.equal(compact(walk.incrementor),"level=dirname(level)");
call(walk,"syncDirectory",["level"]);
call(publish.catchClause,"removeTemporary",["staged.path"]);
const publication = seq(op("objectDir"),"(.onExists "+op("link")+" "+op("hashExisting")+")",
  op("unlinkStage"),op("protect"),op("syncShard"),op("syncObjects"));
fs.writeFileSync(path.join(out,"ImageStoreProgram.lean"),[
  "import ImageStoreIR","namespace HarnessSecurity.ImageStoreProgram","open ImageStoreIR",
  "def rootParts : List String := "+JSON.stringify(roots),"def tempDir := "+JSON.stringify(tmp),
  "def objects := "+JSON.stringify(target.arguments[1].text),"def prefixSize := "+prefix,
  "def createMode := "+Number(create.arguments[2].getText()),"def finalMode := "+Number(mode.getText()),
  "def program (stageMatches : Bool) : Code :=",
  "  .seq "+staged+" (if stageMatches then (.onError "+publication+" "+cleanup+") else "+cleanup+")",
  "end HarnessSecurity.ImageStoreProgram",""].join("\n"));
