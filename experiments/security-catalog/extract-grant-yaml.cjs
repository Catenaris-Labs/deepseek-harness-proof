// Project the scalar operations used by a DSH login token (nonempty ASCII 33..126).
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {createHash}=require("node:crypto");
const {createRequire}=require("node:module");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const base="packages/credentials/credentials-local";
const req=createRequire(path.resolve(dsh,base,"package.json"));
const pkg=path.dirname(req.resolve(path.join(process.env.DSH_YAML_ROOT||"yaml","package.json")));
assert.equal(req(path.join(pkg,"package.json")).version,"2.9.0");
const pins=require("./grant-yaml-pins.json");
function source(file,root=pkg){
  const bytes=fs.readFileSync(path.join(root,file));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),pins[file],file);
  return parse(bytes.toString());
}
const local=source(base+"/src/index.ts",dsh);
const render=decl(local,"renderRecord");
assert.ok(render.getText().includes("document.setIn(['records', key], record)"));
assert.equal(only(render,ts.isReturnStatement).expression.getText(),"document.toString()");
const writer=source("dist/stringify/stringifyString.js"), fold=source("dist/stringify/foldFlowLines.js");
const reader=source("dist/compose/resolve-flow-scalar.js");
const compose=source("dist/compose/compose-scalar.js");
assert.ok(decl(compose,"findScalarTagByTest").getText().includes("tag.test?.test(value)"));
assert.ok(decl(writer,"plainString").getText().includes("tag.test?.test(str)"));
assert.ok(decl(writer,"doubleQuotedString").getText().includes("JSON.stringify(value)"));
const syntax=only(decl(writer,"plainString"),n=>n.kind===ts.SyntaxKind.RegularExpressionLiteral && n.getText().startsWith("/^["));
const flow=only(decl(writer,"plainString"),n=>n.kind===ts.SyntaxKind.RegularExpressionLiteral && n.getText().startsWith("/[["));
const esc=decl(reader,"escapeCodes").initializer;
const result=[];
function fn(name,args,type,expr){result.push("function "+name+"("+args+"): "+type+" { return "+expr+"; }");}
function chars(name,regex,probe) {
  const re=new RegExp(regex.getText().slice(1,-1));
  const codes=Array.from({length:94},(_,i)=>i+33).filter(i=>re.test(probe(String.fromCharCode(i))));
  fn(name,"code: number","boolean",codes.map(i=>"code === "+i).join(" || "));
}
chars("yamlLeadingIndicator",syntax,c=>c+"a");
chars("yamlFlowDelimiter",flow,c=>c);
const allowed=esc.properties.filter(p=>['"','\\'].includes(p.name.text));
assert.deepEqual(allowed.map(p=>p.name.text),['"','\\']);
for(const p of allowed) assert.equal(p.name.text,p.initializer.text);
fn("yamlQuotedEscape","code: number","boolean",allowed.map(p=>"code === "+p.name.text.charCodeAt(0)).join(" || "));
const j=decl(decl(fold,"foldFlowLines"),"j").initializer;
fn("yamlFoldCut","i: number, escEnd: number, escStart: number","number",j.getText());
const quoted=decl(writer,"quotedString");
for(const test of ['hasDouble && !hasSingle','hasSingle && !hasDouble','singleQuote ? singleQuotedString : doubleQuotedString'])
  assert.ok(quoted.getText().includes(test));
const single=decl(writer,"singleQuotedString");
assert.ok(single.getText().includes('value.replace(/\'/g, "\'\'")'));
assert.ok(decl(reader,"singleQuotedValue").getText().includes('.replace(/\'\'/g, "\'")'));
// The tag-order and regex grammar of the v1.2 core schema are pinned.
for(const file of Object.keys(pins).filter(f=>f.startsWith("dist/schema/") || f.includes("stringifyPair") || f.includes("stringifyCollection")))source(file);
const tags=new (req(pkg).Document)().schema.tags.filter(tag=>tag.default && tag.test);
const wordTags=tags.filter(tag=>tag.tag.endsWith(":null") || tag.tag.endsWith(":bool") || tag.test.test(".inf"));
assert.equal(tags.length,8);assert.equal(wordTags.length,3);
function cases(word) {
  return [...word].reduce((xs,c)=>xs.flatMap(x=>[...new Set([c.toLowerCase(),c.toUpperCase()])].map(k=>x+k)),[""]);
}
const words=["","~",...["null","true","false",".inf",".nan"].flatMap(cases).flatMap(s=>[s,"+"+s,"-"+s])];
const permitted=words.filter(s=>wordTags.some(tag=>tag.test.test(s)));
fn("yamlWordTag","s: string","boolean",permitted.map(s=>"s === "+JSON.stringify(s)).join(" || "));
// The block document recognizer uses the exact ordered property names from
// the two record constructors, and yaml's default two-space block indentation.
const account=source("packages/account/deepseek-account/src/index.ts",dsh);
// Bind the manual deletion and revocation composition to the pinned call
// order and target. The file mutation and retry semantics are imported.
const removal=only(local,n=>ts.isMethodDeclaration(n) && n.name.getText()==="deleteRecord");
const signout=only(account,n=>ts.isMethodDeclaration(n) && n.name.getText()==="signOut");
function ordered(tree, fragments) {
  const body=tree.getText();
  let cursor=-1;
  for(const fragment of fragments) {
    cursor=body.indexOf(fragment,cursor+1);
    assert.notEqual(cursor,-1,fragment);
  }
}
ordered(removal,["withFileLock(this.spec.filename","await this.reconcileFromDisk()","if (!this.records.has(key)) return",
  "renderRecord(this.text, key, undefined)","await writeFileAtomic(this.spec.filename, nextText",
  "this.records.delete(key)","this.notifyRecordUpdated(key)"]);
ordered(render,["if (record === undefined) deleteSectionEntry(document, 'records', key)","return document.toString()"]);
assert.equal(only(decl(local,"deleteSectionEntry"),n=>ts.isCallExpression(n) &&
  n.expression.getText()==="document.deleteIn").arguments[0].getText(),"[section, key]");
ordered(signout,["await this.ctx.credentials.readRecord(KEY)","if (record !== undefined)","grant.safeParse(record.payload)",
  "parsed.data.issuer !== this.origin","await this.ctx.credentials.deleteRecord(KEY)","this.revoke(parsed.data.token",
  "this.publishSignedOut()"]);
const run=decl(account,"run");
const device=only(decl(run,"deviceRecord"),n=>ts.isObjectLiteralExpression(n) && n.properties.some(p=>p.name.text==="kind"));
const grant=only(run,n=>ts.isCallExpression(n) && n.expression.getText()==="session.commit").arguments[0];
const objectKeys=obj=>obj.properties.map(p=>p.name.text);
assert.deepEqual(objectKeys(device),["kind","payload"]);assert.deepEqual(objectKeys(grant),["kind","payload"]);
const [dk,dp]=device.properties,[gk,gp]=grant.properties;
assert.deepEqual(objectKeys(dp.initializer),["id"]);
assert.deepEqual(objectKeys(gp.initializer),["version","token","issuer"]);
const [ver,tok,issuer]=gp.initializer.properties;
assert.equal(tok.initializer.getText(),"result.data.token");
assert.equal(issuer.initializer.getText(),"this.origin");
const versionSet=only(decl(local,"mutableDocument"),n=>ts.isCallExpression(n) && n.expression.getText()==="document.setIn");
const versionKey=versionSet.arguments[0].elements[0].text;
const recordsSet=only(render,n=>ts.isCallExpression(n)&&n.expression.getText()==="document.setIn");
const section=recordsSet.arguments[0].elements[0].text;
const opt=source("dist/stringify/stringify.js");
const defaults=opt.getText();
assert.ok(defaults.includes("defaultStringType: 'PLAIN'") && defaults.includes("lineWidth: 80") && defaults.includes("minContentWidth: 20"));
const doc=new (req(pkg).Document)();
const indentProp=only(decl(opt,"createStringifyContext"),n=>ts.isPropertyAssignment(n) && n.name.text==="indentStep");
assert.equal(doc.options.indent,undefined);
const step=indentProp.initializer.whenFalse.text;
assert.equal(step,"  ");
const ind=n=>step.repeat(n);
const keyLine=(depth,prop)=>ind(depth)+prop+":";
const q=JSON.stringify;
fn("yamlBeforeDevice","key: string","string",q(keyLine(0,versionKey)+" "+decl(local,"DOCUMENT_VERSION").initializer.text+"\n"+
  keyLine(0,section)+"\n"+ind(1))+" + key + "+q(":\n"+keyLine(2,dk.name.text)+" "+dk.initializer.text+"\n"+
  keyLine(2,dp.name.text)+"\n"+keyLine(3,dp.initializer.properties[0].name.text)+" "));
fn("yamlBeforeToken","key: string","string",q(ind(1))+" + key + "+q(":\n"+keyLine(2,gk.name.text)+" "+gk.initializer.text+
  "\n"+keyLine(2,gp.name.text)+"\n"+keyLine(3,ver.name.text)+" "+ver.initializer.text+"\n"+keyLine(3,tok.name.text)+" "));
fn("yamlAfterToken","origin: string","string",q("\n"+keyLine(3,issuer.name.text)+" ")+" + origin + "+q("\n"));
fs.writeFileSync(path.join(out,"GrantYamlProgram.ts"),result.join("\n")+"\n");
