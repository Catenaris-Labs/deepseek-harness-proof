const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { file } = require("./source-fixture.cjs")(compiler, pi);
const { ts, only, decl, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const src = n => file("coding-agent/src/" + n + ".ts");
const tree = src("cli/credential-print");
const fn = pinned(decl(tree,"resolveCredentialForPrint"),"82b9eec23ef24758613d1eecef179ca811d641ae6abc1506112f1d62f2d4e884");
const main = pinned(decl(src("main"),"runAuthCommand"),"efaa9e21fd829f302983c8afafeeb1946fd24871b627c55243242b49f6d8691e");
const parse = pinned(decl(src("cli/auth-command"),"parseAuthCommand"),"e72711d3e2027c1b93c9960e93ea640da9cfa96343d01f3c7692871da16473e9");
const condition = (node,start) => only(node,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith(start)).expression.getText();
const skip = ["api_key","bearer_token"].map(k => only(fn,n=>ts.isIfStatement(n)&&ts.isContinueStatement(n.thenStatement)&&
  n.expression.getText().startsWith('kind === "' + k + '"')).expression.getText().replaceAll("type ","listed "));
const validate = pinned(decl(src("cli/auth-command"),"validateAuthCommandArgs"),
  "20a9e6b9d608ce8deb9a0f4fa0dd27a92c2ac1f90073e1e0884b079c2027fbfb");
const extra = condition(validate,"args.apiKey !== undefined").replace("args.apiKey !== undefined","inlineKey")
  .replace("args.messages.length","messages").replace("args.fileArgs.length","files");
const unknown = condition(validate,"args.unknownFlags.size").replace("args.unknownFlags.size","unknown");
const missing = validate.body.statements.filter(n=>ts.isIfStatement(n)&&n.expression.getText()==="!provider && !model");
assert.equal(missing.length,1);
const kind = decl(parse,"kind").initializer.getText().replaceAll("args[1]","label").replace("undefined",'""');
const opt = only(fn,n=>ts.isConditionalExpression(n)&&n.whenTrue.getText().includes("minOAuthValidityMs"));
const expiry = decl(tree,"DEFAULT_BEARER_TOKEN_MIN_EXPIRY_MS").initializer.getText().replaceAll("_","");
const success = condition(fn,"credentials.length === 1").replace("credentials.length","count");
const sink = only(main,n=>ts.isCallExpression(n)&&n.expression.getText()==="process.stdout.write"&&
  n.arguments[0].templateSpans[0].expression.getText()==="credential").arguments[0];
assert.equal(sink.templateSpans.length,1);
const resolver=src("core/model-resolver");
for (const [name,hash] of Object.entries({
  resolveCliModel:"f89b85ffd7551a9ab52e502c1bb910cadb56d15e2ab504caa3ee7de473be86cf",
  resolveModelReference:"6757579ec475df26ea3b5ba5014f9abba04eb9b6aa0d5f81da38517c8bd47b01",
  resolveText:"990419205bd125a5274404b1c48bcee707e91fcb08f83d2171bf26825accb277",
  selectReference:"ac6f0c02e07017b5579c09e5ffa8108881e83d3c160ac8a4bba8f2ed5ae986c7",
  selectFuzzy:"5f3a9de1682ac4446b03f0685597c6a8ccad50ca7ca40662646e79b16befad8f",
  bestFuzzyMatch:"99a98c43a433d2cc4575de6cc5908fc92a662be092ca30622ca5504cce2b9249",
  buildFallbackModel:"f1c25a8f8cb51e0c6e4207180a86257e724e7e59b66cfef1e73045967d734d18",
  splitProviderPrefix:"3aaf67762a5fd053a7e673c14834fb0bf65592c2317a971e981d0065b53daa13",
  splitThinkingSuffix:"e7a609fcfa7d2b2015726c6631ed8a2cc00a63a58578c9ca75a678dc41385dd8",
  fuzzyMatches:"f84e89c9acdd29728c4a11ce8da4c15c93949ff9a9cac71ec0c7bb5a912cb17a",
  isAlias:"3a56667998d15a95e4a8fe1635a6147a1fcebd8b538bfaf09898db9bb712afa6",
})) pinned(decl(resolver,name),hash);
const generated = [
  "function ppReject(unknown: number, messages: number, files: number, inlineKey: boolean, provider: boolean, model: boolean): boolean { return ("+
    unknown+") || ("+extra+") || ("+missing[0].expression.getText()+"); }",
  "function ppKind(label: string): string { return "+kind+"; }",
  "function ppSkip(kind: string, listed: string): boolean { return ("+skip.join(") || (")+"); }",
  "function ppMinimum(kind: string): boolean { return "+opt.condition.getText()+"; }",
  "function ppDefaultMs(): number { return "+expiry+"; }",
  "function ppOne(count: number): boolean { return "+success+"; }",
  "function ppLine(value: string): string { return value + "+JSON.stringify(sink.templateSpans[0].literal.text)+"; }",
];
fs.writeFileSync(path.join(out,"PiPrintProgram.ts"),generated.join("\n")+"\n");
