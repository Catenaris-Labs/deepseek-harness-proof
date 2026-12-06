const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { file } = require("./source-fixture.cjs")(compiler, pi);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const src = name => file("coding-agent/src/" + name + ".ts");
const command = src("cli/auth-command"), check = src("cli/auth-check");
const main = pinned(decl(src("main"), "runAuthCommand"), "efaa9e21fd829f302983c8afafeeb1946fd24871b627c55243242b49f6d8691e");
const parse = pinned(decl(command, "parseAuthCommand"), "e72711d3e2027c1b93c9960e93ea640da9cfa96343d01f3c7692871da16473e9");
pinned(decl(command, "validateAuthCommandArgs"), "20a9e6b9d608ce8deb9a0f4fa0dd27a92c2ac1f90073e1e0884b079c2027fbfb");
pinned(decl(command, "getAuthCredential"), "58f936a85ad7fec589c2b244fb12296a62676756e5f463cd3bfbcdcf73e092ea");
pinned(decl(check, "checkProviderAuth"), "cb5196fefe80c68126bb4379ebcf17f3346f4f232b5f156c8d6b5463466d7168");
const read = pinned(decl(check, "getProviderCredential"), "ed15a50516ef1fc00628f8874f14aedd4553cce5a120484541f78a5e5d930753");
const method = (tree, name) => only(tree, n => ts.isMethodDeclaration(n) && n.body && n.name.getText() === name);
const readonly = only(src("core/auth-storage"), n => ts.isClassDeclaration(n) && n.name.text === "ReadOnlyAuthStorage");
const disk = pinned(method(readonly,"load"),"d629c23177fcedbdb6034c7558104669189cbf824334d2c6ca74e88ffc6c08de");
pinned(method(readonly,"read"),"6b9c8a62aaf5665b775e5e43162e5ff6f4e7f7c4527da438be4424a393f60232");
pinned(method(src("core/runtime-credentials"),"read"),"321ead7486bdbe227304a31aa02276bf3112c1ca2aea1deabf3bb82f42144915");
pinned(method(src("core/model-runtime"),"checkAuth"),"1220746acf718cf24f63e47441e2c425143d57cfeeebfd49ddf61d270106413a");
const registry = file("ai/src/models.ts");
pinned(method(registry,"checkAuth"),"a021e9fe2e6ff5f06521ddb9739cc4d1abc538e8056022d5327ba0f49f3512a8");
pinned(method(registry,"checkProviderAuth"),"92c47a0f0120227b38d814200157b99c3566e292cbbc4472560bbc17ddb45745");
const oauth = only(disk,n => ts.isIfStatement(n) && n.expression.getText().startsWith('value.type === "oauth"')).expression.getText()
  .replace("value.type","kind").replace('typeof value.access === "string"',"access")
  .replace('typeof value.refresh === "string"',"refresh").replace('typeof value.expires === "number"',"numberExpiry")
  .replace("Number.isFinite(value.expires)","finite");
const api = only(disk,n => ts.isIfStatement(n) && n.expression.getText() === "validKey && validEnv").expression;
const gate = only(main, n => ts.isIfStatement(n) && n.expression.getText().startsWith("command.credentials &&"));
const mode = only(read, ts.isIfStatement);
const code = only(main, n => ts.isBinaryExpression(n) && n.left.getText() === "process.exitCode" &&
  ts.isConditionalExpression(n.right) && n.right.condition.getText().startsWith("result.status"));
const flags = ["credentials","json","noRefresh"].map(name => {
  assert.equal(decl(parse, name).initializer.getText(), "false");
  const group = only(parse, n => ts.isIfStatement(n) && n.expression.getText().includes('arg === "--json" ||'));
  const test = only(group.expression, n => ts.isBinaryExpression(n) && n.left.getText() === "arg" &&
    n.right.text === (name === "noRefresh" ? "--no-refresh" : "--" + name));
  return "function pcFlag" + name[0].toUpperCase() + name.slice(1) + "(arg: string): boolean { return " + test.getText() + "; }";
});
const writes = [];
function visit(n) {
  if (ts.isCallExpression(n) && n.expression.getText() === "process.stdout.write") writes.push(n.arguments[0]);
  ts.forEachChild(n, visit);
}
visit(main);
assert.equal(writes.length, 2);
assert.equal(writes[1].templateSpans[0].expression.getText(),"output");
const lineEnding = JSON.stringify(writes[1].templateSpans[0].literal.text);
const generated = [...flags,
  "function pcOauthRow(kind: string, access: boolean, refresh: boolean, numberExpiry: boolean, finite: boolean): boolean { return " + oauth + "; }",
  "function pcApiRow(validKey: boolean, validEnv: boolean): boolean { return " + api.getText() + "; }",
  "function pcExport(credentials: boolean, status: string): boolean { return " +
    gate.expression.getText().replace("command.credentials","credentials").replace("result.status","status") + "; }",
  "function pcStored(refresh: boolean, kind: string): boolean { return " +
    mode.expression.getText().replace("options.refresh","refresh").replace("credential?.type","kind") + "; }",
  "function pcExit(status: string): number { return " + code.right.getText().replaceAll("result.status","status") + "; }",
  "function pcLine(output: string): string { return output + " + lineEnding + "; }"];
fs.writeFileSync(path.join(out, "PiCheckOutputProgram.ts"), generated.join("\n")+"\n");
