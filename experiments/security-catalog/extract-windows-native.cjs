const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = function extract(compiler,dsh,out) {
  const {file} = require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only,decl,pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const acl = n=>file("sandbox/sandbox-windows-acl/src/"+n+".ts");
  const proc = file("subprocess/win32-process/src/process.ts");
  const pabi = file("subprocess/win32-process/src/abi.ts"), tabi=acl("win32-abi");
  const pin = (f,n,hash)=>pinned(decl(f,n),hash);
  const index=acl("index"), token=acl("token");
  pinned(only(index,ts.isConstructorDeclaration),"7129365903c5315e4f55d48a94c5410e5f3de31e0585a9237d79e6616e9495e7");
  const init=pin(index,"init","3df8561e612d0ac49978a7f58f61c2362f671e1a9f24a0e601d232433c8d62b5");
  pin(index,"spawn","83d217e3e8afc7f9d5b16d59282a03ea95979f5d3625f4127c6514295baf85ea");
  pin(token,"buildRestrictingSids","7ebc9deeae64ac51f28d4a3f28723d2daed28d028cee2b1d0ac4e4a8bc26d898");
  const mint=pin(token,"createRestrictedToken","b5aa0d7d3b88b9ee69565bb1e07e98c10a96dc76f75acc13a88a51d0bf08c774");
  pin(token,"restrictTokenIntegrity","48d0a128542c7748e5d36f52cf847c98dee5baee2f848bd09a329e212f99c19f");
  pin(token,"setTokenDefaultDaclGrant","e0eebf273455efa5ae67b95b9a74e6c3dcefb2d3e0e95d7b7ac9d5c6f09d23e3");
  pin(acl("spawn"),"spawnSandboxedInherited","0c37e5333087692ce6694f1128f91d976492469497b83dc2b598bf5ffe61574c");
  const inherit=pin(proc,"spawnInheritedJobProcess","a304cba214a0e70da38f5d64ae4941f280e430bcfe3a90be9fcf623e2aa0a6b7");
  const job=pin(proc,"spawnJobProcess","99f7f6314c0c0756589aeb9e1de2b192c1aed31e1ac4f28d0cde3b4e4194f6c7");
  const create=pin(proc,"createRestrictedProcess","6e9b2f768c0651108fe8a05185b60460f37b6cb93d922bcc132c2f066b019d9a");
  const limit=pin(proc,"createKillOnCloseJob","b18bff113624400176c48a7deebc3f8583aa5dddfeb2f35abc070898d7fb2545");
  pin(proc,"buildCommandLine","0e8c436188f16cf49d880ef07da9838e11da11bc1f09dcf8cc6b999d5774d7c9");
  pin(proc,"quoteArg","d2232850837069703d74a3896f10bd306f9167951c00798d796d577b0393344d");
  const call=(tree,n)=>only(tree,x=>ts.isCallExpression(x)&&x.expression.getText()===n);
  const num=(f,n)=>Number(decl(f,n).initializer.getText());
  const constant=(f,expr)=>num(f,expr.name.text);
  const mintCall=call(mint,"api.createRestrictedToken"), flags=mintCall.arguments[1];
  assert.deepEqual(mintCall.arguments.slice(2,6).map(x=>x.getText()),["0","null","0","null"]);
  const branch=decl(mint,"restrictingSids").initializer.arguments[0];
  assert.deepEqual(branch.whenTrue.elements.map(x=>x.getText()),["logonSid","known.world"]);
  assert.deepEqual(branch.whenFalse.whenFalse.elements.map(x=>x.getText()),["logonSid","known.world","...writeSids"]);
  const fallback=call(init,"setTokenDefaultDaclGrant").arguments[2];
  assert.equal(fallback.getText(),"this.tempWriteSidPtr ?? this.writeSidPtr ?? worldSid");
  const spawn=call(create,"api.createProcessAsUserW");
  assert.deepEqual(spawn.arguments.map(x=>x.getText()),["options.token","null","commandLine","null","null","1","creationFlags","null","options.cwd","startupInfo","processInfo"]);
  const boundaries=acl("path-boundary");
  const contains=pin(boundaries,"containsDirectory","51f019a31d84c2ff75b3862b6f1cfa2ff36baae228ba3162b836629ad7184c93");
  pin(boundaries,"assertPrivateTempDisjoint","1231b7502a81fed89a8bd1e199c35e67a8dd515c3e29d93e0126a0aeb681a2f7");
  const names = {logonSid:"logon","known.world":"world"};
  const fixed = "["+branch.whenTrue.elements.map(x=>names[x.getText()]).join(",")+"]";
  const toLean=["namespace HarnessSecurity.WindowsNativeData",
    "def tokenFlags : Nat := "+(constant(tabi,flags.left)|constant(tabi,flags.right)),
    "def suspended : Nat := "+constant(pabi,call(inherit,"createRestrictedProcess").arguments[3]),
    "def killOnClose : Nat := "+constant(pabi,call(limit,"information.writeUInt32LE").arguments[0]),
    "def restricting (read : Bool) (logon world : Nat) (writes : List Nat) := "+fixed+" ++ (if read then [] else writes)",
    "end HarnessSecurity.WindowsNativeData"];
  const checked=only(contains,ts.isReturnStatement).expression.getText();
  const expression=checked.replace("isAbsolute(relation)","absolute").replace(/relation\.startsWith\([^)]+\)/,"up");
  assert.equal(expression,"relation === '' || (!absolute && relation !== '..' && !up)");
  const guards=["function nativeInside(relation: string, absolute: boolean, up: boolean): boolean { return "+expression+"; }"];
  const lower=(name,arg,type,expr,term)=>guards.push("function "+name+"("+arg+": "+type+"): boolean { return "+
    arg+" "+expr.operatorToken.getText()+" "+term+"; }");
  lower("nativeReadOnly","mode","string",branch.condition,branch.condition.right.getText());
  lower("nativeNoWrite","count","number",branch.whenFalse.condition,branch.whenFalse.condition.right.getText());
  const failed=only(job,n=>ts.isIfStatement(n)&&ts.isBlock(n.thenStatement)&&n.expression.left?.getText()==="created").expression;
  lower("nativeCreateFailed","code","number",failed,failed.right.getText());
  const resume=only(job,n=>ts.isIfStatement(n)&&n.expression.left?.expression?.getText()==="api.resumeThread").expression;
  lower("nativeResumeFailed","code","number",resume,Number(resume.right.getText()));
  fs.writeFileSync(path.join(out,"WindowsNativeData.lean"),toLean.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"WindowsNativeProgram.ts"),guards.join("\n")+"\n");
};
