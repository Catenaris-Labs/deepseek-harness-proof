// Project scalar decisions and the literal well-known paths from the pinned source.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const [compiler, pi, out] = process.argv.slice(2);
const {parse, ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
function tree(name, hash) {
  const bytes = fs.readFileSync(path.join(pi,"packages/mcp/src/oauth",name+".ts"));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),hash,name);
  return parse(bytes.toString());
}
const discovery = tree("discovery","de8cff7045d767ecd92237a357ed60db60774814119cfacb51c1391a36b5a218");
const flow = tree("flow","3dc2a411b48627370cf55fe274e92a24334fcd9524939c2944ed84c500dd33fe");
const types = tree("types","7371f37257e886e09010f43e05e7db5872a4c6a852e7cfb8310397401239f63b");
const src = [];
function emit(name,args,type,expr) { src.push("function md"+name+"("+args+"): "+type+" { return "+expr+"; }"); }
const result = (tree,name) => decl(tree,name).body.statements[0].expression.getText();
emit("Miss","status: number","boolean",result(discovery,"isDiscoveryMiss"));
emit("Loopback","hostname: string","boolean",result(flow,"loopback"));
emit("Http","protocol: string","boolean",result(types,"isHttpUrl").replaceAll("url.protocol","protocol"));
const refused = only(decl(flow,"secureEndpoint"),ts.isIfStatement).expression.getText();
emit("Refused","protocol: string, isLoopback: boolean","boolean",refused.replace("url.protocol","protocol").replace("loopback(url.hostname)","isLoopback"));
function paths(name,node) {
  const expressions = [];
  function visit(n) {
    if (ts.isNewExpression(n) && n.expression.getText()==="URL" && n.arguments?.length===2) expressions.push(n.arguments[0]);
    ts.forEachChild(n,visit);
  }
  visit(node);
  for (const [i,n] of expressions.entries()) {
    if (ts.isStringLiteral(n)) emit(name+i,"","string",JSON.stringify(n.text));
    else {
      assert.equal(n.templateSpans.length,1);
      emit(name+i,"suffix: string","string",JSON.stringify(n.head.text)+" + suffix + "+JSON.stringify(n.templateSpans[0].literal.text));
    }
  }
}
paths("Candidate",decl(discovery,"buildAuthorizationServerDiscoveryUrls"));
paths("Resource",decl(discovery,"discoverProtectedResourceMetadata"));
paths("Token",decl(flow,"tokenRequest"));
const grant = only(decl(flow,"refreshAuthorization"),ts.isNewExpression).arguments[0];
assert.equal(grant.properties[1].initializer.getText(),"options.refreshToken");
emit("GrantField","","string",JSON.stringify(grant.properties[0].name.getText()));
emit("GrantValue","","string",grant.properties[0].initializer.getText());
emit("RefreshField","","string",JSON.stringify(grant.properties[1].name.getText()));
const request = decl(flow,"tokenRequest");
const verb = only(request,n=>ts.isPropertyAssignment(n) && n.name.getText()==="method");
emit("Method","","string",verb.initializer.getText());
fs.writeFileSync(path.join(out,"PiMcpDiscoveryProgram.ts"),src.join("\n")+"\n");
require("./extract-pi-mcp-client-auth.cjs")({flow,ts,decl,only,out});
