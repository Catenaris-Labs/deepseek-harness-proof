const fs=require("node:fs");
const path=require("node:path");
const assert=require("node:assert/strict");
const {createHash}=require("node:crypto");

module.exports=function extract(compiler,root,out){
  const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const pins=require("./sources.json");
  function source(file){
    const bytes=fs.readFileSync(path.join(root,file));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["dsh:"+file],file);
    return parse(bytes.toString());
  }
  const local=source("packages/credentials/credentials-local/src/index.ts"), atomic=source("packages/util/atomic-write/src/index.ts");
  const call=(parent,fn)=>only(parent,n=>ts.isCallExpression(n)&&n.expression.getText()===fn);
  const argumentText=n=>n.arguments.map(a=>a.getText());
  const prop=(obj,k)=>obj.properties.find(p=>p.name?.text===k).initializer;
  const uses=[];
  function all(n){if(ts.isCallExpression(n)&&n.expression.getText()==="writeFileAtomic")uses.push(n);ts.forEachChild(n,all);}
  all(local);
  const sites=[["ref","write","nextText","this.notifyUpdated"],["record","modifyRecord","nextText","this.notifyRecordUpdated"],
    ["erase","deleteRecord","nextText","this.notifyRecordUpdated"],["migration","migrateFlatDocument","migrated","this.ctx.logger.info"]];
  assert.equal(uses.length,sites.length);
  const modes=[];
  const guards={ref:"value === undefined && existing === undefined",record:"next === undefined",
    erase:"!this.records.has(key)",migration:"migrated === undefined"};
  for(const [tag,name,content,notice] of sites){
    const fn=decl(local,name), lock=call(fn,"withFileLock"), body=lock.arguments[1];
    assert.equal(lock.arguments[0].getText(),"this.spec.filename");
    const skip=only(body,n=>ts.isIfStatement(n)&&n.expression.getText()===guards[tag]);
    assert.ok(ts.isReturnStatement(skip.thenStatement));guards[tag]=skip.expression.getText();
    const w=call(body,"writeFileAtomic");assert.ok(uses.includes(w));
    assert.deepEqual(argumentText(w).slice(0,2),["this.spec.filename",content]);
    assert.ok(w.end<call(body,notice).getStart());
    if(tag!=="migration")assert.ok(call(body,"this.reconcileFromDisk").end<w.pos);
    else assert.deepEqual(argumentText(call(body,"readFile")),["this.spec.filename","'utf8'"]);
    modes.push([tag,...["mode","dirMode"].map(k=>Number(prop(w.arguments[2],k).getText()))]);
  }
  const replace=decl(atomic,"writeFileAtomic"), mkdir=call(replace,"mkdir"), temp=decl(replace,"temp").initializer;
  assert.equal(mkdir.arguments[0].getText(),"dirname(filename)");
  const directory=mkdir.arguments[1];
  assert.equal(prop(directory,"recursive").kind,ts.SyntaxKind.TrueKeyword);
  const optionalMode=directory.properties.find(ts.isSpreadAssignment).expression;
  assert.equal(optionalMode.condition.getText(),"options.dirMode === undefined");
  assert.equal(optionalMode.whenTrue.properties.length,0);
  assert.equal(prop(optionalMode.whenFalse,"mode").getText(),"options.dirMode");
  assert.equal(temp.templateSpans[0].expression.getText(),"filename");
  assert.equal(temp.templateSpans[1].expression.getText(),"randomBytes(6).toString('hex')");
  const block=only(replace,ts.isTryStatement), create=call(block.tryBlock,"writeFile"), rename=call(block.tryBlock,"renameAtomicTemp");
  assert.deepEqual(argumentText(create).slice(0,2),["temp","content"]);assert.equal(prop(create.arguments[2],"mode").getText(),"options.mode");
  assert.deepEqual(argumentText(rename),["temp","filename"]);assert.ok(create.end<rename.getStart());
  assert.deepEqual(argumentText(call(block.catchClause,"rm")),["temp","{ force: true }"]);
  const retry=decl(atomic,"renameAtomicTemp");
  assert.deepEqual(argumentText(call(retry,"rename")),["temp","filename"]);
  const transient=decl(atomic,"WINDOWS_TRANSIENT_RENAME_ERRORS").initializer.arguments[0].elements.map(e=>e.text);
  const get=k=>Number(decl(atomic,"WINDOWS_RENAME_RETRY_"+k).initializer.getText());
  const next=call(retry,"Math.min");assert.equal(argumentText(next)[0],"delay * 2");
  assert.equal(argumentText(next)[1],"WINDOWS_RENAME_RETRY_MAX_MS");
  const guard=only(retry,n=>ts.isIfStatement(n)&&n.expression.getText().includes("WINDOWS_RENAME_RETRY_LIMIT")).expression;
  assert.ok(guard.left.getText()==="retries"&&guard.operatorToken.getText()===">=");
  const isTransient=decl(atomic,"isTransientWindowsRenameError").body.statements;
  assert.equal(isTransient[0].expression.getText(),"process.platform !== 'win32'");
  assert.equal(isTransient[0].thenStatement.expression.kind,ts.SyntaxKind.FalseKeyword);
  assert.equal(isTransient[1].expression.expression.getText(),"WINDOWS_TRANSIENT_RENAME_ERRORS.has");
  const release=decl(atomic,"withFileLock").body.statements.at(-1);
  assert.ok(ts.isTryStatement(release));assert.ok(call(release.tryBlock,"operation"));
  assert.deepEqual(argumentText(call(release.finallyBlock,"rm")),["lockPath","{ force: true }"]);
  const data=["namespace HarnessSecurity.SecretFileData","inductive Site"];
  for(const [tag] of modes)data.push("  | "+tag);
  data.push("  deriving DecidableEq, BEq, Repr","def modes : Site → Nat × Nat");
  for(const [tag,f,d] of modes)data.push("  | ."+tag+" => ("+f+","+d+")");
  data.push("def flag := "+JSON.stringify(prop(create.arguments[2],"flag").text),"def joiner := "+JSON.stringify(temp.templateSpans[0].literal.text),
    "def ending := "+JSON.stringify(temp.templateSpans[1].literal.text),"def tries : Nat := "+get("LIMIT"),"def initialDelay : Nat := "+get("INITIAL_MS"),
    "end HarnessSecurity.SecretFileData");
  fs.writeFileSync(path.join(out,"SecretFileData.lean"),data.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"SecretFileProgram.ts"),[
    "function sfSkipRef(unset: boolean, present: boolean): boolean { return "+guards.ref.replace("value === undefined","unset").replace("existing === undefined","!present")+"; }",
    "function sfSkipRecord(returned: boolean): boolean { return "+guards.record.replace("next === undefined","!returned")+"; }",
    "function sfSkipDelete(present: boolean): boolean { return "+guards.erase.replace("this.records.has(key)","present")+"; }",
    "function sfSkipMigration(recognized: boolean): boolean { return "+guards.migration.replace("migrated === undefined","!recognized")+"; }",
    "function sfTransient(windows: boolean, code: string): boolean { return windows && ("+transient.map(x=>"code === "+JSON.stringify(x)).join(" || ")+"); }",
    "function sfNextDelay(delay: number): number { return delay * 2 < "+get("MAX_MS")+" ? delay * 2 : "+get("MAX_MS")+"; }"
  ].join("\n")+"\n");
};
