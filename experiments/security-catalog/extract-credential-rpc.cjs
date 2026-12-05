const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
module.exports=function extract(compiler,root,out,z){
  const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {declarations,load}=require("./source-fixture.cjs")(compiler,root);
  const pins=require("./sources.json"), quote=JSON.stringify;
  const source=name=>{
    const rel="packages/"+name+".ts",bytes=fs.readFileSync(path.join(root,rel));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["dsh:"+rel],rel);
    return parse(bytes.toString());
  };
  const api=source("api/settings-controller/src/credentials"), local=source("credentials/credentials/src/index");
  const card=source("client/ui-settings-web-search/src/client/web-search-card-controller");
  const forms=source("client/ui-primitives/src/settings-form/form-model"), models=source("client/ui-settings-models/src/client/operations");
  const call=(n,name)=>only(n,x=>ts.isCallExpression(x)&&x.expression.getText()===name);
  const args=n=>n.arguments.map(x=>x.getText());
  const expr=(n,name)=>decl(n,name).initializer;
  const code=n=>n.getText().replace(/\s+/g,"");
  const pattern=call(expr(api,"credentialRefSchema"),"z.string().regex").arguments[0].getText();
  assert.equal(pattern,"/^[A-Za-z_][A-Za-z0-9_]*$/");assert.equal(expr(local,"REF_PATTERN").getText(),pattern);
  const set=decl(api,"set"), unset=decl(api,"unset");
  for(const [m,fn] of [["set",set],["unset",unset]]){
    const req=call(fn,"parseRequest");assert.equal(req.arguments[0].text,"credentials."+m);
    assert.equal(req.arguments[1].getText(),m+"RequestSchema");
    const names=m==="set"?["ref","value"]:["ref"];
    assert.deepEqual(req.arguments[2].properties.map(x=>x.name.text),names);
    const service=call(fn,"this.provider"), write=call(fn,"this.write");
    assert.ok(req.end<service.getStart()&&service.end<write.getStart());
    assert.deepEqual(args(call(fn,"credentials."+m)),m==="set"?["branded","request.value"]:["branded"]);
    assert.equal(fn.body.statements.at(-1).expression.kind,ts.SyntaxKind.AwaitExpression);
  }
  const fault=n=>only(n,x=>ts.isNewExpression(x)&&x.expression.getText()==="RemoteError").arguments;
  const reject=fault(decl(api,"write")), missing=fault(decl(api,"provider")),bad=fault(decl(api,"parseRequest"));
  assert.deepEqual(reject.slice(1).map(code),["errorinstanceofError?error.message:String(error)","{ref}","{cause:error}"]);
  const names=["credentialRefSchema","setRequestSchema","unsetRequestSchema"];
  const schemas=load(declarations(api,names),"({setRequestSchema,unsetRequestSchema})",{z});
  const errors=schemas.setRequestSchema.safeParse({ref:"",value:""}).error.issues;
  assert.deepEqual(errors.map(e=>e.path),[["ref"],["value"]]);
  assert.equal(schemas.setRequestSchema.safeParse({ref:"A",value:" "}).success,true);
  const data=["namespace HarnessSecurity.CredentialRpcData"];
  const vars={badCode:bad[0].text,badPrefix:bad[1].head.text,missingCode:missing[0].text,missingMessage:missing[1].text,
    rejected:reject[0].text,refIssue:JSON.stringify(errors[0]),valueIssue:JSON.stringify(errors[1])};
  for(const [k,v] of Object.entries(vars))data.push("def "+k+" := "+quote(v));
  fs.writeFileSync(path.join(out,"CredentialRpcData.lean"),data.concat("end HarnessSecurity.CredentialRpcData").join("\n")+"\n");
  const read=decl(card,"readCredential"),key=decl(card,"writeKey");
  assert.deepEqual(args(call(key,"this.ctx.remote.credentials.set")),["ref","value"]);
  assert.deepEqual(args(call(key,"this.readCredential")),["ref"]);
  assert.equal(code(key.body.statements.at(-1).expression),"(awaitthis.readCredential(ref))?.[ref]?.configured??false");
  const stop=only(read,x=>ts.isIfStatement(x)&&code(x.expression)==="this.disposed||!response.ok");
  const stale=only(read,x=>ts.isIfStatement(x)&&code(x.expression)==="sequence!==this.credentialReadSequence");
  assert.equal(code(stale.thenStatement),"returnviews");
  assert.equal(code(call(read,"this.ctx.remote.credentials.describe").arguments[0]),"names");
  for(const op of ["storeCredential","removeCredential"]){
    const prop=only(decl(models,"createModelsOperations"),x=>ts.isPropertyAssignment(x)&&x.name.text===op);
    assert.equal(code(prop.initializer.body.statements.at(-1).expression),"response.ok?undefined:response.error.message");
  }
  const member=name=>only(forms,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const save=member("save"),plan=member("plan");
  assert.equal(code(expr(plan,"value")),"staged.text.trim()");
  assert.equal(code(call(plan,"secret.write").arguments[0]),"value");
  assert.ok(call(save,"this.staged.clear"));assert.ok(call(save,"item.run"));
  const predicate=stop.expression.getText().replace("this.disposed","disposed").replace("response.ok","ok");
  const cleared=only(save,n=>ts.isIfStatement(n)&&n.expression.getText()==="landed");
  assert.ok(call(cleared,"this.staged.clear"));
  const program=["function cwReadStops(disposed: boolean, ok: boolean): boolean { return "+predicate+"; }",
    "function cwStale(sequence: number, latest: number): boolean { return "+stale.expression.getText().replace("this.credentialReadSequence","latest")+"; }"];
  fs.writeFileSync(path.join(out,"CredentialRpcProgram.ts"),program.join("\n")+"\n");
};
