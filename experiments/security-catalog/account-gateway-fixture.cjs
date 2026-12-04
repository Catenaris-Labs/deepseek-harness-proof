module.exports=function accountGateway(compiler,dsh,onStateGraph){
  const runtime=require("./gateway-runtime-fixture.cjs")(compiler,dsh);
  const {Remote,z,cls}=runtime;
  const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const src=file("account/deepseek-account/src/index.ts");
  const PlatformAuthError=load(cls(file("account/deepseek-account/src/protocol.ts"),"PlatformAuthError"),"PlatformAuthError");
  const grant=load(declarations(src,["grant"]),"grant",{z});
  const accountClass=src.statements.find(n=>ts.isClassDeclaration(n)&&n.name?.text==="DeepSeekAccount");
  // Keep every method, including undecorated ones. Bypass boot-time I/O and
  // supply the account's fixed binding separately from the native marker list.
  const body=accountClass.members.filter(ts.isMethodDeclaration).map(m=>m.getText()).join("\n");
  const compiled=ts.transpileModule("class Account {"+body+"}",{compilerOptions:{
    target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS,experimentalDecorators:false}}).outputText;
  const Account=Function("Remote","Service","grant","KEY","PlatformAuthError",
    compiled+"\nreturn Account")(Remote,{init:Symbol("init")},grant,"fixture-key",PlatformAuthError);
  const descriptors=require("./account-typert-fixture.cjs")(compiler,dsh,z,onStateGraph);
  return {...runtime,Account,descriptors};
};
