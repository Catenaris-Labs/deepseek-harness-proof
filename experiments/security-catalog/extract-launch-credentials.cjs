const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = function extract(compiler,root,out) {
  const {ts,parse,decl,only,pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler,root);
  const boot = file("boot/app-boot/src/index.ts");
  const launch = file("util/launch-environment/src/index.ts");
  const provider = file("credentials/credentials-local/src/index.ts");
  const checked = (tree,name,hash) => pinned(decl(tree,name),hash);
  const method = (name,hash) => pinned(only(provider,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name),hash);
  const appSource = name => parse(fs.readFileSync(path.join(root,"apps/cli/src",name),"utf8"));
  const cli = decl(appSource("bin.ts"),"runCli");
  const profile = only(cli,n=>ts.isCaseClause(n)&&n.expression.text==="profile");
  const run = only(profile,n=>ts.isCallExpression(n)&&n.expression.getText()==="runProfile");
  assert.equal(run.arguments[0].properties.find(p=>p.name?.getText()==="environment").initializer.getText(),"loadLayeredEnv('dsh')");
  const app = appSource("profile-boot.ts");
  const provide = only(app,n=>ts.isCallExpression(n)&&n.expression.getText()==="hostCtx.provide"&&n.arguments[0]?.getText()==="DSH_LAUNCH_ENVIRONMENT_KEY");
  assert.equal(provide.arguments[1].getText(),"options.environment");
  const body = provide.parent.parent.statements;
  const next = body[body.indexOf(provide.parent)+1];
  assert.ok(ts.isAwaitExpression(next.expression) && next.expression.expression.expression.getText()==="hostCtx.plugin");
  assert.equal(next.expression.expression.arguments[0].getText(),"PluginPackages");
  const bootGuard = checked(boot,"isBootstrapOnly","845428cd394a1275f6219c04f7d4bdae226b21ce3b4e3623a4d064cefdac7bdc");
  const homeGuard = checked(boot,"isHomeLayerRouteName","899e77ab1a72231b79cfcd0fb8e6a3da8aa362d2cf9894bb21410a1656d7a76f");
  checked(boot,"readEnvLayer","be1c9329fc55d26eddfb9098c9f993596c482b79c19d00ec447b2e58dd19fae6");
  checked(boot,"loadLayeredEnv","6d8d82197b06b1d883a1448dd706648ea3ce625eafbddbd477048908c7cde607");
  checked(launch,"lookupKey","85af9feca337d387e257cac9599d8b9ffe0b3cb236fab6e62afa81cb4007f9d5");
  checked(launch,"createLaunchEnvironmentSnapshot","8908a0d0a1111bb05bc5397c81491657e2c8a97f25829a824e252153496a9af3");
  checked(launch,"launchEnvironmentOf","32d0e5744f0077a2e1e4e7d1742b1139c68efa82d32ad7133f93bb59e6b494e8");
  const proc = method("inherited","25b4253be95d25c140be3d6eac57574a3e8dda347452fad2487234208c968a22");
  const fallback = method("dotenvFallback","057e43a22326a4b5335f46d0a043048471c8e930835b143042a30392c01f6e35");
  method("resolve","49f02019511d366208522d80d8700e94ad114e863303352f261ef7bdf955ef15");
  method("describe","db3f06166b9be1e335670b3e9acdbcae9c4322f151a1935647b5f956d735595c");
  function strings(arr) {
    assert.ok(ts.isArrayLiteralExpression(arr) && arr.elements.every(ts.isStringLiteral));
    return JSON.stringify(arr.elements.map(e=>e.text));
  }
  const sets = [["blockedNames","BOOTSTRAP_NAMES"],["blockedPrefixes","BOOTSTRAP_PREFIXES"],["proxyNames","HOME_LAYER_PROXY_NAMES"],["endpointNames","HOME_LAYER_ENDPOINT_NAMES"]];
  const defs = sets.map(([name,upstream])=>{
    const n=decl(boot,upstream).initializer;
    return "def "+name+" : List String := "+strings(ts.isNewExpression(n)?n.arguments[0]:n);
  });
  function sources(m) {
    return strings(only(m,n=>ts.isCallExpression(n)&&ts.isPropertyAccessExpression(n.expression)&&n.expression.name.text==="getFrom").arguments[1]);
  }
  defs.push("def order : List String := "+strings(decl(launch,"SOURCE_ORDER").initializer),
    "def inheritedSources : List String := "+sources(proc),"def dotenvSources : List String := "+sources(fallback));
  const auth = file("account/deepseek-auth/src/index.ts");
  const search = file("web/web-search-deepseek/src/index.ts");
  const defaults = file("web/web-search-deepseek/src/provider.ts");
  checked(auth,"unconnected","192171385f9ac97fbd8f54c8822bf06596fc4b80c1843b00c78c387331120d1c");
  checked(search,"resolveOptions","9921b3e1c630a6842a1e02270e53f6740655a269a1432214c457db2648bdad31");
  for(const [name,tree,id] of [["accountKey",auth,"DEEPSEEK_BASE_URL_ENV"],["searchKey",search,"SEARCH_BASE_URL_ENV"],
    ["accountDefault",auth,"OFFICIAL_BASE_URL"],["searchDefault",defaults,"DEEPSEEK_DEFAULT_BASE_URL"]]){
    const v=decl(tree,id).initializer;assert.ok(ts.isStringLiteral(v));
    defs.push("def "+name+" : String := "+JSON.stringify(v.text));
  }
  fs.writeFileSync(path.join(out,"LaunchCredentialData.lean"),["namespace HarnessSecurity.LaunchCredentialData",...defs,"end HarnessSecurity.LaunchCredentialData",""].join("\n"));
  function boolean(name,expr,lhs,rhs) {
    assert.ok(ts.isBinaryExpression(expr));
    assert.equal(expr.left.getText(),lhs);assert.equal(expr.right.getText(),rhs);
    return "function "+name+"(a: boolean, b: boolean): boolean { return a "+expr.operatorToken.getText()+" b; }";
  }
  const nonempty = m=>m.body.statements.at(-1).expression.condition;
  assert.equal(nonempty(proc).getText(),nonempty(fallback).getText());
  fs.writeFileSync(path.join(out,"LaunchCredentialProgram.ts"),[
    boolean("lcProtected",bootGuard.body.statements.at(-1).expression,"BOOTSTRAP_NAMES.has(upper)","BOOTSTRAP_PREFIXES.some(prefix => upper.startsWith(prefix))"),
    boolean("lcHomeRoute",homeGuard.body.statements[0].expression,"HOME_LAYER_PROXY_NAMES.has(name.toUpperCase())","HOME_LAYER_ENDPOINT_NAMES.has(name)"),
    boolean("lcNonempty",nonempty(proc),"entry !== undefined","entry.value.length > 0"),""
  ].join("\n"));
};
