const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const api = file("fs/tool-fs/src/edit.ts");
const parser = decl(api,"parseEditArgs");
const guards = parser.body.statements.slice(0,-1);
const fields = parser.body.statements.at(-1).expression.properties;
assert.deepEqual(fields.map(p=>[p.name.text,p.initializer.getText()]),[
  ["filePath","args.file_path"],["oldString","args.old_string"],["newString","args.new_string"],
  ["replaceAll","args.replace_all ?? false"]
]);
const conditions = guards.map(stmt => {
  assert.ok(ts.isIfStatement(stmt) && ts.isThrowStatement(stmt.thenStatement));
  return stmt.expression.getText().replace("args.file_path.trim().length === 0","blankPath")
    .replace("args.old_string.length === 0",'oldText === ""').replaceAll("args.old_string","oldText")
    .replaceAll("args.new_string","newText");
});
const execute = only(api,n=>ts.isMethodDeclaration(n) && n.name.getText()==="execute");
assert.match(execute.getText(),/const input = parseEditArgs\(args\)/);
assert.match(execute.getText(),/ctx\.fs\.resolve\(input\.filePath, await sessionResolveOptions\(ctx, exec\)\)/);
const preview = only(api,n=>ts.isMethodDeclaration(n) && n.name.getText()==="presentCall");
const card = preview.body.statements[0].expression;
assert.deepEqual(card.properties.map(p=>p.name.text),["card","title","diffs","locations"]);
assert.deepEqual(card.properties.map(p=>p.initializer.getText().replace(/\s+/g,"")),[
  "'diff'", "`Edit${args.file_path}`", "[{path:args.file_path,oldText:args.old_string||null,newText:args.new_string}]",
  "[{path:args.file_path}]"
]);
assert.equal(card.properties[1].initializer.head.text,"Edit ");
const io = file("fs/fs-local/src/fsio.ts");
const read = decl(io,"readForEdit").getText();
assert.match(read,/if \(buffer.includes\(0\)\)/);
assert.match(read,/normalizeLineEndings\(raw\), lineEndings: detectLineEndings\(raw\)/);
assert.match(decl(io,"decodeUtf8").getText(),/new TextDecoder\('utf-8', \{ fatal: true \}\).decode\(buffer\)/);
const endings = decl(io,"detectLineEndings");
const slice = only(endings,n=>ts.isCallExpression(n) && n.expression.getText()==="raw.slice");
assert.equal(slice.arguments[0].text,"0");
const last = endings.body.statements.at(-1).expression;
assert.equal(last.whenTrue.text,"CRLF"); assert.equal(last.whenFalse.text,"LF");
assert.equal(last.condition.getText(),"crlfCount > lfCount");
fs.writeFileSync(path.join(out,"ApprovedEditProgram.ts"),
  "function aeValid(blankPath: boolean, oldText: string, newText: string): boolean {\n"+
  conditions.map(c=>"  if ("+c+") return false;").join("\n")+"\n  return true;\n}\n"+
  "function aeSample(): number { return "+slice.arguments[1].text+"; }\n"+
  "function aeCRLF(crlfCount: number, lfCount: number): boolean { return "+last.condition.getText()+"; }\n");
