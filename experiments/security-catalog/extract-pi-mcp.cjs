// Pin the configuration and transport code used in the file-to-request proof.
const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
const assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {ts,parse,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
function tree(name,hash) {
  const data=fs.readFileSync(path.join(pi,"packages",name+".ts"));
  assert.equal(crypto.createHash("sha256").update(data).digest("hex"),hash,"Review changes in "+name);
  return parse(data.toString("utf8"));
}
const folder="coding-agent/src/extensions/mcp/";
const config=tree(folder+"config","1362d4a1edb095540553c693b2776f3a86edbc8d4e91a63c99596dc7cf5bae95");
const entry=tree(folder+"index","6254e1d8df435b4a57e9c59202a396c960c2c763f016fe2f602a4b35a5f5f054");
tree(folder+"runtime","873130710dd737e5721319fc07d9ea0e6677034163accd43c4fc41cf54e474bd");
const appValidator=tree("coding-agent/src/core/mcp-servers","68a6dbcb43b6cf1baf284c375a1ba2c96d99bc6af8b355c963664b55666ef450");
const shared=tree("mcp/src/config","dc4d7cd3af7cf7e7c891cf491e60dc51f3e52a0a80ae2bdc65d3ec1fa45fa814");
tree("mcp/src/naming","286fe6ba1e4030f45968914db89412648b146296265bbd07765473349a164324");
const registry=tree("coding-agent/src/core/model-registry","f4ced2d92df9097647aba7da3ae0bb273fa8089e966be15dba880db51d5dee0b");
const keyRead=decl(registry,"getApiKeyForProvider").body.statements[0];
assert.equal(keyRead.tryBlock.statements[0].expression.getText(),"(await this.runtime.getAuth(provider))?.auth.apiKey");
assert.equal(keyRead.catchClause.block.statements[0].expression.getText(),"undefined");
const wire=tree("mcp/src/transports/streamable-http","8469ea6d42e1776527cfe027dfb32ff78f8ef06f52886e161e06485ad6a6b075");
const source=[];
function add(name,args,result,expr){source.push("function mc"+name+"("+args+"): "+result+" { return "+expr+"; }");}
const keys=decl(config,"OVERRIDE_KEYS").initializer.elements.map(n=>JSON.stringify(n.text));
add("OverrideKey","key: string","boolean",keys.map(v=>"key === "+v).join(" || "));
const override=decl(shared,"isMcpServerOverride").body.statements[0].expression.getText();
add("Override","command: boolean, url: boolean, type: boolean","boolean",
  override.replace(/entry\.(command|url|type) === undefined/g,"!$1"));
const deny=only(decl(config,"readConfigFile"),n=>ts.isIfStatement(n)&&n.expression.getText().includes('"url" in config'));
add("Deny","scope: string, hasUrl: boolean, hasAuth: boolean","boolean",
  deny.expression.getText().replace('"url" in config',"hasUrl").replace("config.auth","hasAuth"));
const hosts=decl(appValidator,"LOOPBACK_HOSTS").initializer.elements.map(n=>JSON.stringify(n.text));
const check=only(decl(appValidator,"checkAuth"),n=>ts.isIfStatement(n)&&n.expression.getText().includes("parsed.protocol"));
const denied=check.expression.getText().replace("parsed.protocol","scheme")
  .replace("LOOPBACK_HOSTS.includes(parsed.hostname)","("+hosts.map(v=>"host === "+v).join(" || ")+")");
const urlCheck=only(decl(shared,"validateHttpFields"),n=>ts.isIfStatement(n)&&n.expression.getText().includes("URL.canParse"));
assert.ok(urlCheck.expression.getText().includes("/^https?:$/"));
add("ProviderUrl","scheme: string, host: string","boolean",
  '(scheme === "http:" || scheme === "https:") && !('+denied+')');
const enabled=decl(entry,"isEnabled").body.statements[0].expression;
assert.equal(enabled.getText(),"server.entry.config.enabled !== false");
add("Enabled","present: boolean, enabled: boolean","boolean","!present || enabled");
const set=only(decl(wire,"buildHeaders"),n=>ts.isCallExpression(n)&&n.expression.getText()==="headers.set"&&n.arguments[0].text==="Authorization");
const template=set.arguments[1];
assert.equal(template.templateSpans[0].expression.getText(),"token");
add("Bearer","token: string","string",JSON.stringify(template.head.text)+" + token");
fs.writeFileSync(path.join(out,"PiMcpProgram.ts"),source.join("\n")+"\n");
const methodCalls=(fn,name)=>only(decl(wire,fn),n=>ts.isCallExpression(n)&&n.expression.getText()===name);
const post=methodCalls("send","this.authorizedFetch"),stream=methodCalls("openSseStream","this.authorizedFetch");
const shutdown=methodCalls("close","this.fetch"),forward=methodCalls("authorizedFetch","this.fetch");
const option=(obj,key)=>only(obj,n=>ts.isPropertyAssignment(n)&&n.name.getText()===key).initializer;
assert.equal(option(post.arguments[1],"body").getText(),"JSON.stringify(message)");
assert.equal(shutdown.arguments[0].getText(),"this.url");
assert.equal(forward.arguments[0].getText(),"this.url");
for(const node of [shutdown,forward]) {
  assert.ok(!node.arguments[1].properties.some(p=>ts.isSpreadAssignment(p)||p.name.getText()==="redirect"));
}
const methods=[["Post",post.arguments[0]],["Stream",stream.arguments[0]],["Close",option(shutdown.arguments[1],"method")]];
fs.writeFileSync(path.join(out,"PiMcpRedirectProgram.ts"),methods.map(([name,literal])=>{
  assert.ok(ts.isStringLiteral(literal));
  return "function mc"+name+"Method(): string { return "+JSON.stringify(literal.text)+"; }";
}).join("\n")+"\n");
