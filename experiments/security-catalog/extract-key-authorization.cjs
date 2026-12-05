const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = function extract(compiler,root,out) {
  const {ts,decl,pinned,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler,root);
  const api = file("credentials/credentials/src/index.ts");
  const key = file("credentials/credentials/src/api-key.ts");
  const auth = file("account/deepseek-auth/src/index.ts");
  const checked = (src,n,h) => pinned(decl(src,n),h);
  checked(api,"resolveCredentialRef","49676726d2b47851313416eaf8d819b98bdf89f903189e300cb71f9628da50b7");
  checked(api,"credentialRefConfigured","e69600f111bf02350f8007be4869ad4e0f82728ea9522d8363ea51bffb3c2e96");
  checked(auth,"authorize","d7a4222ee2eceb89e43a5484231c403565b5727151ca4e6b2e0df5787e8af53e");
  const candidate = checked(auth,"apiKey","b1a6728cc49e55771457db106550658e18a2c7fa862b01b7043b33a244a4e6fa");
  const invalid = only(candidate,ts.isThrowStatement).expression.arguments[1];
  assert.ok(ts.isStringLiteral(invalid));
  const defaultRef = decl(auth,"DEEPSEEK_API_KEY").initializer.arguments[0];
  const headers = only(candidate,ts.isForOfStatement).expression.right;
  assert.ok(ts.isArrayLiteralExpression(headers)&&headers.elements.every(ts.isStringLiteral));
  const check = checked(key,"normalizeApiKey","28a09eac7cab381a48eaf2edc84aed897ac4360d38862fb587cea532cba693eb").body.statements;
  const pattern = decl(key,"LEGAL_API_KEY").initializer.getText();
  const bounds = /^\/\^\[\\x([\da-f]{2})-\\x([\da-f]{2})\]\+\$\/$/i.exec(pattern);
  assert.ok(bounds,"review changed key character class");
  const program=["function keyVisible(code: number): boolean { return code >= "+parseInt(bounds[1],16)+" && code <= "+parseInt(bounds[2],16)+"; }"];
  const reasons=check.slice(1,3).map(s=>{
    const field=s.thenStatement.expression.properties.find(p=>p.name.getText()==="reason");
    assert.ok(ts.isStringLiteral(field.initializer));return field.initializer.text;
  });
  assert.deepEqual(check.slice(1,3).map(s=>s.expression.getText()),["value.length === 0","!LEGAL_API_KEY.test(value)"]);
  program.push("function keyVerdict(empty: boolean, legal: boolean): string { if (empty) return "+JSON.stringify(reasons[0])+"; if (!legal) return "+JSON.stringify(reasons[1])+"; return 'ok'; }");
  fs.writeFileSync(path.join(out,"KeyAuthorizationProgram.ts"),program.join("\n")+"\n");
  const diag=checked(auth,"unusableKey","b3a6071614fccd6d9e043a5479775ec1124de5954111e9e2523ea30a3a565dc4");
  function render(node,slots){
    if(ts.isStringLiteral(node))return JSON.stringify(node.text);
    if(ts.isBinaryExpression(node)&&node.operatorToken.kind===ts.SyntaxKind.PlusToken)
      return render(node.left,slots)+" ++ "+render(node.right,slots);
    assert.ok(ts.isTemplateExpression(node));
    const pieces=[JSON.stringify(node.head.text)];
    for(const s of node.templateSpans){const k=s.expression.getText();assert.ok(Object.hasOwn(slots,k));pieces.push(slots[k],JSON.stringify(s.literal.text));}
    return pieces.join(" ++ ");
  }
  const defect=decl(diag,"defect").initializer.properties;
  const defs=defect.map(p=>"def "+p.name.getText()+" (reference : String) := "+render(p.initializer,{reference:"reference"}));
  const outer=render(diag.body.statements.at(-1).expression,{owner:"owner",reference:"reference","defect[reason]":"detail"});
  fs.writeFileSync(path.join(out,"KeyAuthorizationData.lean"),["namespace HarnessSecurity.KeyAuthorizationData",...defs,
    "def format (owner reference detail : String) := "+outer,"def invalidCode := "+JSON.stringify(invalid.text),
    "def defaultRef := "+JSON.stringify(defaultRef.text),"def defaultHeaders : List String := "+JSON.stringify(headers.elements.map(h=>h.text)),
    "end HarnessSecurity.KeyAuthorizationData",""].join("\n"));
};
