const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function extract(compiler,dsh,out) {
  const {decl,only,ts,pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler,dsh);
  const tree = file("sandbox/sandbox-windows-acl/src/runner.ts");
  const parser = pinned(decl(tree,"parseArgs"),"e2f531c23e346568102ef4adfa199ca9dc92b3751faa60b9348f3578dcbfad21");
  const main = pinned(decl(tree,"main"),"3692c6dfc8d77ffacfaf83db4e130b719e74f5594dc74a684a15f9a0ccb8c84f");
  pinned(decl(tree,"requireDirectory"),"8615476c3a66e307629a2b61c169612327c5e60dfc011a9867172ba01533b633");
  const boundary = file("sandbox/sandbox-windows-acl/src/path-boundary.ts");
  pinned(decl(boundary,"containsDirectory"),"51f019a31d84c2ff75b3862b6f1cfa2ff36baae228ba3162b836629ad7184c93");
  pinned(decl(boundary,"isTempRootInsideWorkspace"),"9073d0a794a8cdcaefc026d8f7a4a0b3195a85d138d6e63ea6f1b9ef2fbcb585");
  const table = only(parser,ts.isSwitchStatement).caseBlock.clauses.filter(ts.isCaseClause);
  const data = ["namespace HarnessSecurity.WindowsRunnerData",
    "inductive Field | workspace | temp | mode | writeSid | parsedTempWriteSid",
    "def field : String → Option Field"];
  for (const c of table) {
    const assign = c.statements[0].expression;
    assert.equal(assign.right.getText(),"value");
    data.push("  | "+JSON.stringify(c.expression.text)+" => some ."+assign.left.getText());
  }
  data.push("  | _ => none","end HarnessSecurity.WindowsRunnerData");
  const guards = [];
  function lower(name,args,expression,replacements) {
    let text = expression.getText();
    for (const [needle,value] of replacements) {
      assert.ok(text.includes(needle),needle);
      text=text.replaceAll(needle,value);
    }
    guards.push("function "+name+"("+args+"): boolean { return "+text+"; }");
  }
  const seam=decl(main,"seamManaged").initializer;
  lower("aclManaged","hasWork: boolean, hasTemp: boolean",seam,[
    ["parsed.writeSid !== undefined","hasWork"],["parsed.tempWriteSid !== undefined","hasTemp"]]);
  const cond = prefix => only(main,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith(prefix)).expression;
  lower("aclReadReject","mode: string, managed: boolean",cond("parsed.mode === 'read-only' &&"),
    [["parsed.mode","mode"],["seamManaged","managed"]]);
  lower("aclPartial","mode: string, missingWork: boolean, missingTemp: boolean",cond("parsed.mode === 'workspace-write' &&"),
    [["parsed.mode","mode"],["parsed.writeSid === undefined","missingWork"],["parsed.tempWriteSid === undefined","missingTemp"]]);
  const supported=only(parser,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("mode !==")).expression;
  lower("aclUnknown","mode: string",supported,[]);
  fs.writeFileSync(path.join(out,"WindowsRunnerProgram.ts"),guards.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"WindowsRunnerData.lean"),data.join("\n")+"\n");
};
