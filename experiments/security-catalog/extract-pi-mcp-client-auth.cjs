// flow is parsed and SHA-256 checked by the discovery extractor.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
module.exports = function extract({flow,ts,decl,only,out}) {
  const branches = [...decl(flow,"selectClientAuthMethod").body.statements].slice(1);
  function projected(n) {
    return n.getText().replace(/\s+/g," ").replaceAll("information.client_secret","hasSecret")
      .replace("hinted &&","recognized &&").replace('["client_secret_basic", "client_secret_post", "none"].includes(hinted)','true')
      .replaceAll("supported.length === 0","empty").replaceAll("supported.includes(hinted)","acceptHint")
      .replaceAll('supported.includes("client_secret_basic")',"basic").replaceAll('supported.includes("client_secret_post")',"post")
      .replaceAll('supported.includes("none")',"publicClient").replace("hinted as ClientAuthMethod","hint");
  }
  const first = branches[0].expression;
  const known = only(first,ts.isArrayLiteralExpression).elements.map(n=>"hint === "+JSON.stringify(n.text)).join(" || ");
  const last=branches.pop();
  assert.ok(ts.isReturnStatement(last));
  let choice=projected(last.expression);
  for (const branch of branches.reverse()) {
    assert.ok(ts.isIfStatement(branch) && !branch.elseStatement);
    const body=ts.isBlock(branch.thenStatement)?branch.thenStatement.statements[0]:branch.thenStatement;
    assert.ok(ts.isReturnStatement(body));
    choice="("+projected(branch.expression)+") ? ("+projected(body.expression)+") : ("+choice+")";
  }
  const apply=decl(flow,"applyClientAuthentication");
  const header=only(apply,n=>ts.isCallExpression(n) && n.expression.getText()==="headers.set");
  const prefix=header.arguments[1].head.text;
  assert.equal(header.arguments[1].templateSpans[0].expression.getText(),'Buffer.from(`${information.client_id}:${information.client_secret}`).toString("base64")');
  const src=[
    "function caKnown(hint: string): boolean { return "+known+"; }",
    "function caMethod(hint: string, recognized: boolean, hasSecret: boolean, empty: boolean, acceptHint: boolean, basic: boolean, post: boolean, publicClient: boolean): string { return "+choice+"; }",
    "function caHeader(encoded: string): string { return "+JSON.stringify(prefix)+" + encoded; }"
  ];
  fs.writeFileSync(path.join(out,"PiMcpClientAuthProgram.ts"),src.join("\n")+"\n");
};
