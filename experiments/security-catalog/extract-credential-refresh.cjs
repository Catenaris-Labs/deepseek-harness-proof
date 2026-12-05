const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function extract(compiler, root, out) {
  const {ts, decl, pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler, root);
  const local = file("credentials/credentials-local/src/index.ts");
  const method = (name, hash) => pinned(decl(local,name),hash).body.statements;
  const describe = method("describeYamlError","90e072bf7ab4230b377e5c0fa4d991f06d7548148ef59bfa9b4add6dfca3c28c");
  const reconcile = method("reconcileFromDisk","751524dc3304bc2133f5d87d40e97fcd6f046d03d8e65b2ddf83ab4466dcc118");
  const refresh = method("refresh","0248ff9661f55063872b6da832b7c2a406b3ad4f15eefe31a8d2cdc995a3ecd6");
  const parse = method("parseCredentialsDocument","7e6274c938064764ea36728c7fff2c2c0ca1275bb456ddc8c94b020a99763395");
  const ignored = method("warnIgnoredKeys","bb125eb2be0f6cd6320def5387baab2ed49c5ad90211404d64b8ca79eb42a4ca");
  method("isENOENT","bf52ae9bf1bcc1ec4ba305981f48648cfee675dbca1df48ac7f19aa27bede7e5");
  const literal = JSON.stringify;
  function template(node, replacements) {
    assert.ok(ts.isTemplateExpression(node));
    const parts = [literal(node.head.text)];
    for (const span of node.templateSpans) {
      const expr = span.expression.getText();
      assert.ok(Object.hasOwn(replacements,expr),expr);
      parts.push(replacements[expr],literal(span.literal.text));
    }
    return parts.join(" ++ ");
  }
  const init = s => s.declarationList.declarations[0].initializer;
  assert.equal(init(describe[0]).getText(),"error.linePos?.[0]");
  const where = init(describe[1]);
  assert.equal(where.condition.getText(),"at === undefined");
  const pos = template(where.whenFalse,{"String(at.line)":"toString line","String(at.col)":"toString col"});
  const desc = template(describe[2].expression,{"error.code":"code",where:"suffix"});
  const err = parse[1].thenStatement.statements[0].expression.arguments[0];
  const message = template(err,{filename:"filename","document.errors.map(describeYamlError).join('; ')":"String.intercalate \"; \" errors"});
  const catchBody = refresh[1].catchClause.block.statements;
  const owner = method("assertOwnerOnly","5ca61af92a5036c07e0c531878108ea45133f9f09c1531810ef131b12b31ef14");
  const modeMask = decl(local,"GROUP_OTHER_BITS").initializer;
  assert.equal(init(owner[3]).getText(),"mode & GROUP_OTHER_BITS");
  const deniedMessage = owner[5].expression.arguments[0];
  assert.ok(ts.isBinaryExpression(deniedMessage) && deniedMessage.operatorToken.kind===ts.SyntaxKind.PlusToken);
  const modeText = template(deniedMessage.left,{filename:"filename","(mode & 0o777).toString(8)":"octal"});
  const remedy = template(deniedMessage.right,{filename:"filename"});
  const warn = catchBody[0].expression.arguments;
  assert.deepEqual(warn.slice(1).map(x=>x.getText()),["this.spec.filename"]);
  assert.equal(catchBody[1].expression.arguments[0].getText(),"error");
  const ignoreArgs = ignored[1].expression.arguments;
  assert.deepEqual(ignoreArgs.slice(1).map(x=>x.getText()),["document.ignoredKeys.map(key => JSON.stringify(key)).join(', ')","this.spec.filename"]);
  fs.writeFileSync(path.join(out,"CredentialRefreshData.lean"),[
    "namespace HarnessSecurity.CredentialRefreshData",
    "def position (line col : Nat) : String := "+pos,
    "def describe (code suffix : String) : String := "+desc,
    "def syntaxMessage (filename : String) (errors : List String) : String := "+message,
    "def groupOtherMask : Nat := "+Number(modeMask.getText()),
    "def modeMessage (filename octal : String) : String := "+modeText+" ++ "+remedy,
    "def failureHeading := "+literal(warn[0].text),
    "def ignoredHeading := "+literal(ignoreArgs[0].text),
    "end HarnessSecurity.CredentialRefreshData",""
  ].join("\n"));
  const stop = reconcile[3].expression;
  assert.ok(ts.isBinaryExpression(stop));
  assert.deepEqual([stop.left.getText(),stop.operatorToken.getText(),stop.right.getText()],["text === this.text","||","this.isClosed()"]);
  const rethrow = reconcile[2].catchClause.block.statements[0].expression;
  assert.ok(ts.isPrefixUnaryExpression(rethrow) && rethrow.operand.getText()==="isENOENT(error)");
  fs.writeFileSync(path.join(out,"CredentialRefreshProgram.ts"), [
    "function crSkip(same: boolean, closed: boolean): boolean { return same "+stop.operatorToken.getText()+" closed; }",
    "function crRethrow(missing: boolean): boolean { return "+ts.tokenToString(rethrow.operator)+"missing; }",""
  ].join("\n"));
};
