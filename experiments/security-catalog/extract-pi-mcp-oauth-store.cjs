// Translate the scalar decisions of the pinned Pi MCP OAuth store and token reader.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const [compiler,pi,out]=process.argv.slice(2);
const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
function tree(name,hash){
  const buf=fs.readFileSync(path.join(pi,"packages",name+".ts"));
  assert.equal(crypto.createHash("sha256").update(buf).digest("hex"),hash,name);
  return parse(buf.toString());
}
const store=tree("coding-agent/src/extensions/mcp/oauth","d5a79843404c0cf381c78df365dbc29e461c90233a05d65abe50dd25198776e5");
const naming=tree("mcp/src/naming","286fe6ba1e4030f45968914db89412648b146296265bbd07765473349a164324");
const auth=tree("mcp/src/oauth/auth-provider","4a1cb3920552570759941bd7d489848109e62770d5ed66d38a483a5ade0a9a80");
tree("coding-agent/src/core/auth-storage","e985e018d633f5c5713b9ee48f3d22a75f034da6028f66efcdd7f91b3bff7781");
const src=[];
function emit(name,args,type,expr){src.push("function ms"+name+"("+args+"): "+type+" { return "+expr+"; }");}
const ns=decl(naming,"mcpNamespace").body.statements[0].expression;
assert.equal(ns.templateSpans[0].expression.getText(),'server.replace(/-/g, "_")');
const keys=decl(store,"storeKeys");
assert.equal(decl(keys,"legacyKey").initializer.getText(),"String(new URL(serverUrl))");
const key=only(keys,n=>ts.isTemplateExpression(n));
assert.deepEqual(key.templateSpans.map(s=>s.expression.getText()),["mcpNamespace(name)","legacyKey"]);
emit("Key","normalizedName: string, href: string","string",JSON.stringify(ns.head.text)+" + normalizedName + "+
  JSON.stringify(key.templateSpans[0].literal.text)+" + href");
const unchanged=only(decl(store,"forServer"),n=>ts.isIfStatement(n)).expression.getText();
emit("Keep","own: boolean, old: boolean","boolean",unchanged.replace("states[key]","own").replace("states[legacyKey]","old"));
const drop=decl(decl(store,"remove"),"stored").initializer.getText();
emit("Remove","own: boolean, old: boolean","number",drop.replace("key in states","own").replace("legacyKey in states","old")
  .replace("? key","? 1").replace("? legacyKey","? 2").replace("undefined","0"));
const expiry=decl(auth,"expired").initializer;
assert.equal(expiry.getText(),"state?.tokensExpireAt !== undefined && state.tokensExpireAt - REFRESH_SKEW_MS <= Date.now()");
emit("Skew","","number",decl(auth,"REFRESH_SKEW_MS").initializer.getText());
const early=only(auth,n=>ts.isIfStatement(n)&&n.thenStatement?.getText()==="return token;").expression.getText();
emit("Direct","expired: boolean, refresh: boolean","boolean",early.replace("state?.tokens?.refresh_token","refresh"));
const refresh=decl(auth,"refresh");
const tests=[];
(function visit(n){if(ts.isIfStatement(n))tests.push(n.expression.getText());ts.forEachChild(n,visit);})(refresh);
assert.deepEqual(tests,["state?.tokens?.access_token !== staleToken","!state?.tokens?.refresh_token",'result === "REDIRECT"']);
const changed=tests[0].replace("state?.tokens?.access_token !== staleToken","changed");
const unavailable=tests[1].replace("state?.tokens?.refresh_token","refresh");
emit("LockedAction","changed: boolean, refresh: boolean","number",changed+" ? 0 : "+unavailable+" ? 1 : 2");
fs.writeFileSync(path.join(out,"PiMcpStoreProgram.ts"),src.join("\n")+"\n");
