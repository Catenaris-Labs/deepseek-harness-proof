const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
module.exports=function extract(compiler,pi,out){
  const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const pins=require("./sources.json");
  function tree(rel){
    const key="packages/"+rel+".ts", bytes=fs.readFileSync(path.join(pi,key));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["pi:"+key],key);
    return parse(bytes.toString());
  }
  const src=name=>tree("coding-agent/src/"+name);
  const file=src("modes/interactive/session-share"), ui=src("modes/interactive/interactive-mode");
  const call=(n,fn)=>only(n,x=>ts.isCallExpression(x)&&x.expression.getText()===fn);
  const args=node=>node.arguments.map(n=>n.getText());
  const quote=JSON.stringify;
  const share=decl(file,"shareSession"), radius=decl(file,"tryShareViaRadius"), gist=decl(file,"shareViaGist");
  const setting=decl(src("core/settings-manager"),"getSessionShareDestination").body.statements.at(-1).expression;
  const fallback=decl(src("core/settings-defaults"),"SETTINGS_DEFAULTS").initializer;
  const fallbackValue=only(fallback,n=>ts.isPropertyAssignment(n)&&n.name.text==="sessionShareDestination").initializer.text;
  const route=only(share,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("destination !== "));
  const [handled,strict]=route.thenStatement.statements;
  assert.deepEqual(args(call(handled.expression,"tryShareViaRadius")),["jsonlFile","context"]);
  assert.ok(ts.isReturnStatement(handled.thenStatement));
  assert.ok(ts.isReturnStatement(strict.thenStatement.statements.at(-1)));
  const uiRoute=only(ui,n=>ts.isIfStatement(n)&&n.expression.getText()==='text === "/share"');
  assert.equal(call(uiRoute,"this.handleShareCommand").arguments.length,0);
  assert.ok(call(decl(ui,"handleShareCommand"),"shareSession"));
  assert.deepEqual(args(call(share,"exportSessionForShare")),["jsonlFile","context.session"]);
  const writeHtml=call(share,"context.session.exportToHtml"), handoff=call(share,"shareViaGist");
  assert.ok(route.end<writeHtml.pos && writeHtml.end<handoff.pos);
  assert.deepEqual(args(handoff),["htmlFile","context"]);
  const returns=[];
  function visit(n){
    if(ts.isArrowFunction(n))return;
    if(ts.isReturnStatement(n))returns.push(n);
    ts.forEachChild(n,visit);
  }
  visit(radius);
  assert.deepEqual(returns.filter(n=>n.expression?.kind===ts.SyntaxKind.FalseKeyword).map(n=>n.parent.expression.getText()),["!provider","!token"]);
  assert.ok(returns.every(n=>[ts.SyntaxKind.TrueKeyword,ts.SyntaxKind.FalseKeyword].includes(n.expression?.kind)));
  assert.equal(call(radius,"context.session.modelRuntime.getProvider").arguments[0].text,"radius");
  assert.deepEqual(args(call(radius,"context.session.modelRuntime.getAuth")),['"radius"',"{ minOAuthValidityMs: 5 * 60_000 }"]);
  assert.deepEqual(args(call(radius,"fs.readFileSync")),["tmpFile"]);
  const http=call(radius,"fetch"), init=http.arguments[1], obj=(n,k)=>n.properties.find(p=>(p.name.text??p.name.getText())===k);
  assert.equal(http.arguments[0].getText(),"url");
  assert.equal(obj(init,"body").getText(),"body");
  assert.deepEqual(init.properties.map(p=>p.name.text),["method","headers","body","signal"]);
  const headers=obj(init,"headers").initializer;
  assert.equal(obj(headers,"Authorization").initializer.templateSpans[0].expression.getText(),"token");
  assert.deepEqual(args(call(headers,"String")),["body.byteLength"]);
  const query=[]; // literal URL fields in source order
  function queryArgs(n){
    if(ts.isCallExpression(n)&&n.expression.getText()==="url.searchParams.set")query.push(n.arguments.map(a=>a.text));
    ts.forEachChild(n,queryArgs);
  }
  queryArgs(radius);
  const base=decl(tree("ai/src/providers/radius-config"),"DEFAULT_RADIUS_GATEWAY").initializer.text;
  const endpoint=new URL(decl(radius,"url").initializer.arguments[0].text,base);
  for(const [k,v] of query)endpoint.searchParams.set(k,v);
  const target={scheme:endpoint.protocol,host:endpoint.hostname,port:endpoint.port,pathQuery:endpoint.pathname+endpoint.search};
  fs.writeFileSync(path.join(out,"PiShareTransportData.lean"),["namespace HarnessSecurity.PiShareTransportData",
    ...Object.entries(target).map(([name,value])=>"def "+name+" := "+quote(value)),
    "end HarnessSecurity.PiShareTransportData"].join("\n")+"\n");
  const spawn=call(gist,"spawn"), cli=spawn.arguments[0].text, argv=spawn.arguments[1].elements;
  assert.equal(argv.at(-1).getText(),"tmpFile");
  assert.deepEqual(args(call(share,"spawnSync")).slice(0,2),['"gh"','["auth", "status"]']);
  const trailing=decl(file,"createShareTrailingEntries");
  const row=trailing.body.statements[0].expression.elements[0];
  const data=obj(row,"data").initializer;
  const projection=call(data,"session.state.tools.map").arguments[0].body.expression.properties;
  assert.deepEqual(projection.map(p=>[p.name.text,p.initializer.getText()]),["name","description","parameters"].map(k=>[k,"tool."+k]));
  assert.equal(obj(row,"id").initializer.getText(),"crypto.randomUUID().slice(0, 8)");
  const auth=decl(src("cli/auth-command"),"getAuthCredential");
  assert.ok(auth.getText().includes('/^Bearer\\s+(.+)$/iu'));
  const generated=[
    "function psShareCommand(text: string): boolean { return "+uiRoute.expression.getText()+"; }",
    "function psDestination(destination: string): string { return "+setting.condition.getText()+" ? destination : "+quote(fallbackValue)+"; }",
    "function psTryRadius(destination: string): boolean { return "+route.expression.getText()+"; }",
    "function psStrict(destination: string): boolean { return "+strict.expression.getText()+"; }"];
  fs.writeFileSync(path.join(out,"PiShareProgram.ts"),generated.join("\n")+"\n");
  const vars={endpoint:endpoint.href,method:obj(init,"method").initializer.text,mime:obj(headers,"Content-Type").initializer.text,
    scheme:obj(headers,"Authorization").initializer.head.text,cli,kind:obj(row,"type").initializer.text,tag:obj(row,"customType").initializer.text};
  fs.writeFileSync(path.join(out,"PiShareData.lean"),["namespace HarnessSecurity.PiShareData",
    ...Object.entries(vars).map(([k,v])=>"def "+k+" := "+quote(v)),
    "def gistArgs : List String := ["+argv.slice(0,-1).map(x=>quote(x.text)).join(",")+"]","end HarnessSecurity.PiShareData"].join("\n")+"\n");
};
