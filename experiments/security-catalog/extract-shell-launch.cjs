// Extract stock runner tables, branch predicates and argv layouts from the pinned AST.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = function extract(compiler, dsh, out) {
  const {ts,decl,only,pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler,dsh);
  const method = (tree,name,hash) => pinned(only(tree,n => ts.isMethodDeclaration(n) && n.name.getText() === name),hash);
  const provider = file("sandbox/sandbox-local/src/index.ts");
  method(provider,"selectRunner","fa7cea4290cde8c8db3b0b1351da6ccb04f86a1654d81c41a542cbd09fbe736b");
  const choose = method(provider,"chainVerdict","c07f331ceafc3f5c7e91fb5634d9ce9fc9e1b12dccf510e146a4f7fe62cbe7d7");
  method(provider,"probeRunner","d86a4c1635c6eec14dffd73aad43d743189182f49c5f3f7f91c02819a7c5efbd");
  const confine = method(provider,"confine","dbe6b268e980d75515dcb53e5df48131855f96ebde8e3d3d2b385a0b7cbcec90");
  method(provider,"runnerArgv","40a3f96568a05ec372e848e4060e2c6a834dd53e23f55e1d454467b613a3bae2");
  const guards = [];
  const data = ["namespace HarnessSecurity.ShellLaunchData"];
  const q = JSON.stringify;
  function guard(name,node,old,arg,type) {
    assert.equal(node.left.getText(),old);
    guards.push("function "+name+"("+arg+": "+type+"): boolean { return "+arg+" "+node.operatorToken.getText()+" "+node.right.getText()+"; }");
  }
  const branch = (m,expr) => only(m,n => ts.isIfStatement(n) && n.expression.left?.getText() === expr).expression;
  guard("shellSole",branch(choose,"rest.length"),"rest.length","rest","number");
  guard("shellUsable",branch(choose,"enforcement"),"enforcement","enforcement","string");
  for (const [name,variable,strings] of [["chain","PLATFORM_CHAINS",true],["strength","STATIC_ENFORCEMENT",false]]) {
    const fields = decl(provider,variable).initializer.properties;
    const branches = fields.map(p => {
      const key = p.name.text;
      const value = strings ? "["+p.initializer.elements.map(v=>q(v.text)).join(",")+"]" : q(p.initializer.text);
      return "  | "+q(key)+" => "+value;
    });
    data.push("def "+name+" : String → "+(strings ? "List String" : "String"),...branches,"  | _ => "+(strings ? "[]" : '""'));
  }
  const wrap = only(confine,n=>ts.isArrayLiteralExpression(n) && n.elements[0]?.expression?.getText()==="runnerArgv");
  assert.deepEqual(wrap.elements.map(e=>e.getText()),["...runnerArgv","'--'","...argv"]);
  data.push("def wrap (runner inner : List String) := runner ++ ["+q(wrap.elements[1].text)+"] ++ inner");
  const hashes = {
    bash:["03cb2ad7a583add60e0a5e7acaa347532e203f23fc7e7191f5068697c381422c","182f70d40bfec97a7d75de635f4ee2efdaecfe630cc35df73f374f4c81ae8961","41d8751a42efc1d97db715524c0505bdb0b1b25fc0bcda4774dfb47bfb88c041","68f634637dc4cc0b8732da0e0b8ef65f61975edd3832b1bf3882bd9c7559b47c","41238bef54e944cdc3fd03184735c442eb6e7708c8334b90b676a264f499386b","e4a229a5cbf75f668d98526168f604b97bd1790a6eccf3fb7d17da7816b04e30"],
    pwsh:["2195825ea6a4d0f52557853961beeba781c58c3bfeb9d981b412205b59cf170c","a969d6699205f4788fb8f38aeb3022314da46f0e1a550bbb1fc48c658e965c08","6d78b495bd79b5610d31b03fda5d42ee7bcb2974f70da306dc208915ac29486a","022f4f2caf4f2e330a3ab049b377f01e440166ba388ae38e358acac4b4b7770a","54fbaa02113550bb9bcd7288392f0cd4af258a72f5b0140a12df8ba03ca83ee6","efa9a83b3135e2bfbed230b2706adb657c03207f216f3c253483e3fec4a3832e"]
  };
  for (const shell of ["bash","pwsh"]) {
    const local = file("shell/"+shell+"-local/src/index.ts");
    const sandbox = file("shell/"+shell+"-sandbox/src/index.ts");
    for (const [i,n] of ["resolve","execute","executeArgv","spawnSpec"].entries()) method(local,n,hashes[shell][i]);
    const exec = method(sandbox,"execute",hashes[shell][4]);
    const adapt = method(sandbox,"confine",hashes[shell][5]);
    method(sandbox,"resolve","3d2ab9107937b359d7123d1985aded6af14f4c3e6c6b11ff989abcd4f89b8acc");
    const direct = branch(exec,"mode");
    if (shell === "bash") {
      guard("shellDirect",direct,"mode","mode","string");
      const arr = only(adapt,ts.isArrayLiteralExpression);
      assert.equal(arr.elements.at(-1).getText(),"command");
      data.push("def bash (command : String) := ["+arr.elements.slice(0,-1).map(e=>q(e.text)).join(",")+",command]");
    } else {
      assert.equal(direct.getText(),"mode === 'danger-full-access'");
      const argv = method(local,"argv","b24c66a7fe7d7c54d3f976c896709f2dc3b06d1031e950ddf2a431432a39a0a0");
      const elems = only(argv,ts.isArrayLiteralExpression).elements;
      const preamble = decl(local,"ENCODING_PREAMBLE").initializer.text;
      assert.deepEqual(elems.at(-1).templateSpans.map(x=>x.expression.getText()),["ENCODING_PREAMBLE","spec.command"]);
      data.push("def pwsh (exe command : String) := [exe,"+elems.slice(1,-1).map(e=>q(e.text)).join(",")+","+q(preamble)+" ++ command]");
    }
  }
  const base = fs.readFileSync(path.join(dsh,"packages/bundle/base/cordis.patch.yml"),"utf8");
  for (const [shell,op] of [["bash","==="],["pwsh","!=="]]) {
    const line = base.match(new RegExp("id: "+shell+"-sandbox\\s+name: '@deepseek-ai/dsh-"+shell+"-sandbox'\\s+disabled: !!js (.*)"))[1];
    assert.equal(line,"process.platform "+op+" 'win32'");
    if (shell==="bash") guards.push("function shellWindows(platform: string): boolean { return "+line.replace("process.platform","platform")+"; }");
  }
  fs.writeFileSync(path.join(out,"ShellLaunchData.lean"),data.concat("end HarnessSecurity.ShellLaunchData","").join("\n"));
  fs.writeFileSync(path.join(out,"ShellLaunchProgram.ts"),guards.join("\n")+"\n");
};
