// Project the URLSearchParams serializer embedded in the running Node binary.
const assert = require("node:assert/strict");
module.exports = function projectForm(compiler) {
  const {ts, parse, only, decl, fingerprint} = require("../lemmascript-catalog/source.cjs")(compiler);
  const natives = process.binding("natives");
  const url = parse(natives["internal/url"]), query = parse(natives["internal/querystring"]);
  const params = only(url, n => ts.isClassDeclaration(n) && n.name?.text === "URLSearchParams");
  const checked = [
    [only(params, ts.isConstructorDeclaration), "5938bf0b851c1571505ba3aa14bbc6babcdcb56833f123df6b2dc425d9900c25"],
    [decl(params,"toString"), "5b542c2b11a2ba8c21d017ffaa058064abf633722fe82d7af77765f961371d7e"],
    [decl(url,"serializeParams"), "3185f0e19ba141e1f62a1ea4392d0c979a18b12f9a4d06058ee5499eaeb1ca8c"],
    [decl(query,"encodeStr"), "2f12478b32885386b7582df3f079e6b7dc6bff11109448af94ebf7111c4adbaf"],
  ];
  for (const [node, hash] of checked) assert.equal(fingerprint(node), hash, "Node form serializer changed");
  const table = decl(url,"noEscape").initializer.arguments[0];
  assert.ok(ts.isArrayLiteralExpression(table) && table.elements.length === 128);
  const safe = table.elements.map(n => {assert.ok(["0","1"].includes(n.getText()));return n.text === "1";});
  const runs = [];
  for (let i = 0; i < safe.length; i++) {
    if (!safe[i]) continue;
    const start = i;
    while (safe[i+1]) i++;
    runs.push(start === i ? "n === " + i : "(n >= " + start + " && n <= " + i + ")");
  }
  const special = only(url, n => ts.isBinaryExpression(n) && ts.isElementAccessExpression(n.left) &&
    n.left.expression.getText() === "paramHexTable");
  assert.equal(decl(url,"paramHexTable").initializer.getText(), "hexTable.slice()");
  assert.equal(special.operatorToken.kind,ts.SyntaxKind.EqualsToken);
  assert.equal(special.right.text, "+");
  assert.ok(ts.isNumericLiteral(special.left.argumentExpression));
  const buildHex = only(query, n => ts.isForStatement(n) && n.statement.getText().startsWith("hexTable[i] ="));
  assert.equal(buildHex.getText().replace(/\s+/g,""),
    "for(leti=0;i<256;++i)hexTable[i]='%'+StringPrototypeToUpperCase((i<16?'0':'')+NumberPrototypeToString(i,16));");
  return [
    "function piFormPlain(n: number): boolean { return " + runs.join(" || ") + "; }",
    "function piFormSpace(): number { return " + Number(special.left.argumentExpression.text) + "; }",
  ].join("\n") + "\n";
};
