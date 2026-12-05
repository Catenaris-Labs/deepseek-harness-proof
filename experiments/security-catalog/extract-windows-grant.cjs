// Read the hash inputs, digest offsets, arithmetic and SID layouts from DSH.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function extract(compiler, dsh, out) {
  const {ts, decl, pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler, dsh);
  const tree = file("sandbox/sandbox-windows-acl/src/workspace-sid.ts");
  const local = file("sandbox/sandbox-local/src/index.ts");
  pinned(decl(local, "materializeAclGrant"), "6a7d11c26d18e7564098eb585f0f3473048680c523863ee4141e59cfd3b830fa");
  pinned(decl(local, "windowsAclRunnerArgv"), "2f5f96159d2a508e126c9ab2bd97d243b63ab970b01c9875425ffd3e839f2299");
  const data = ["namespace HarnessSecurity.WindowsGrantData"];
  const hashes = ["9523e9e77374ca755cc1dbbb851f420fe51ddcc074e4bb9b23f93c48a949b23d",
    "fcce64ae3a19c03c6cf699bec9a3fd951b5aa2b6d6c332e343c1a3be11de0278"];
  let reduction;
  for (const [i,name] of ["workspaceWriteSid","tempWriteSid"].entries()) {
    const fn = pinned(decl(tree,name), hashes[i]);
    const digest = decl(fn,"digest").initializer;
    const arg = fn.parameters[0].name.getText();
    const lastUpdate = digest.expression.expression;
    assert.deepEqual(lastUpdate.arguments.map(a=>a.text), [arg,"utf8"]);
    let hashCall = lastUpdate.expression.expression;
    if (i === 1) {
      const [tag,encoding] = hashCall.arguments;
      assert.equal(encoding.text, "utf8");
      data.push("def tempTag : ByteArray := ⟨#["+Array.from(Buffer.from(tag.text,"utf8")).join(",")+"]⟩");
      hashCall = hashCall.expression.expression;
    }
    assert.deepEqual([hashCall.expression.getText(),hashCall.arguments[0].text],["createHash","sha256"]);
    for (const [index,field] of ["first","second"].entries()) {
      const sum = decl(fn,field).initializer;
      const mod = sum.left.expression, power = mod.right.expression.left;
      const base = Number(power.left.text), exp = Number(power.right.text);
      const divisor = base ** exp - Number(mod.right.expression.right.text);
      assert.equal(mod.left.expression.getText(),"digest.readUInt32LE");
      const offset = Number(mod.left.arguments[0].text);
      if (i === 0) data.push("def "+field+"Offset : Nat := "+offset);
      assert.equal(offset, index * 4);
      const expression = "(word "+mod.operatorToken.getText()+" "+divisor+") "+sum.operatorToken.getText()+" "+sum.right.text;
      if (reduction === undefined) reduction = expression;
      assert.equal(expression,reduction);
    }
    const ret = fn.body.statements.at(-1).expression;
    assert.ok(ts.isTemplateExpression(ret));
    assert.deepEqual(ret.templateSpans.map(s=>s.expression.getText()),["first","second"]);
    const [separator,suffix] = ret.templateSpans.map(s=>s.literal.text);
    const format = [JSON.stringify(ret.head.text),"first",JSON.stringify(separator),"second",JSON.stringify(suffix)].join(" ++ ");
    data.push("def "+(i?"tempText":"workText")+" (first second : String) := "+format);
  }
  fs.writeFileSync(path.join(out,"WindowsGrantProgram.ts"),
    "function sidSubauthority(word: number): number { return "+reduction+"; }\n");
  fs.writeFileSync(path.join(out,"WindowsGrantData.lean"), data.concat("end HarnessSecurity.WindowsGrantData","").join("\n"));
};
