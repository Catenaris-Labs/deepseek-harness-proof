// The refresh extractor verifies SHA-256 for both source files before generation.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
module.exports = function recovery({flow, provider, ts, decl, only, out}) {
  const handler = decl(flow, "authorizeMcp");
  const checked = only(handler, n => ts.isArrayLiteralExpression(n) && ts.isPropertyAccessExpression(n.parent));
  const clients = checked.elements.map(n => n.text);
  const grant = only(handler, n => ts.isBinaryExpression(n) && n.left.getText() === "error.code").right.text;
  const loop = only(handler,ts.isForOfStatement);
  const kinds = loop.expression.expression.elements.map(n => n.text);
  assert.deepEqual(kinds,["client","tokens","discovery"]);
  const rows = [];
  const del = decl(provider,"invalidateCredentials");
  function visit(node) {
    if (ts.isIfStatement(node)) {
      const fields = [];
      function deletes(n) {
        if (ts.isDeleteExpression(n)) fields.push(n.expression.name.text);
        ts.forEachChild(n,deletes);
      }
      deletes(node.thenStatement);
      assert.ok(fields.length > 0);
      rows.push("(" + node.expression.getText() + ") && (" +
        fields.map(f => "field === " + JSON.stringify(f)).join(" || ") + ")");
    }
    ts.forEachChild(node,visit);
  }
  visit(del);
  const same = only(handler,n => ts.isBinaryExpression(n) && n.right.getText() === "use.storedClientId");
  assert.equal(same.left.getText(),"(await provider.clientInformation())?.client_id");
  const source = [
    "function mcrClient(code: string): boolean { return "+clients.map(s=>"code === "+JSON.stringify(s)).join(" || ")+"; }",
    "function mcrGrant(code: string): boolean { return code === "+JSON.stringify(grant)+"; }",
    "function mcrKind(i: number): string { return i === 0 ? "+JSON.stringify(kinds[0])+" : i === 1 ? "+
      JSON.stringify(kinds[1])+" : "+JSON.stringify(kinds[2])+"; }",
    "function mcrDrop(kind: string, field: string): boolean { return "+rows.map(s=>"("+s+")").join(" || ")+"; }",
  ];
  fs.writeFileSync(path.join(out,"PiMcpRecoveryProgram.ts"),source.join("\n")+"\n");
};
