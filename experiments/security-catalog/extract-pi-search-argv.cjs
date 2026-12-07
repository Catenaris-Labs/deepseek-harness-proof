// Lower the argument-array construction, in source order. Fail closed on
// unfamiliar mutations, conditionals, or values delivered to spawn.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
const [compiler,pi,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file}=require("./source-fixture.cjs")(compiler,pi);
function source(p) {
  const key="pi:packages/"+p, bytes=fs.readFileSync(path.join(pi,"packages",p));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")[key]);
  return file(p);
}
const q=JSON.stringify;
const gen=["namespace HarnessSecurity.PiSearchSource",
  "structure Operands where", "  root : String", "  pattern : String", "  glob : String",
  "  normalizedGlob : String", "  contextCount : Nat", "  fdLimitText : String",
  "  directory : Bool", "  insensitive : Bool", "  literal : Bool", "  repo : Bool",
  "  pathPattern : Bool", "  relativePattern : Bool", "  winMatcher : Bool", "  escapedRoot : String"];
const terms=new Map(Object.entries({
  ignoreCase:"x.insensitive",literal:"x.literal",glob:"!x.glob.isEmpty", "contextValue > 0":"x.contextCount > 0",
  "String(contextValue)":"toString x.contextCount",pattern:"x.pattern",searchPath:"x.root",isDirectory:"x.directory",
  "glob.replace(/^(!?)(?:\\.\\/)+/, \"$1\")":"x.normalizedGlob",
  "!insideGitRepo":"!x.repo",windowsPathMatcher:"x.winMatcher",isPathPattern:"x.pathPattern",
  isRelativePathPattern:"x.relativePattern", "String(effectiveLimit + 1)":"x.fdLimitText",effectivePattern:"effective"}));
function expr(n) {
  if(ts.isStringLiteral(n)) return q(n.text);
  if(ts.isConditionalExpression(n)) return "(if "+expr(n.condition)+" then "+expr(n.whenTrue)+" else "+expr(n.whenFalse)+")";
  const v=terms.get(n.getText()); assert.ok(v,n.getText()); return v;
}
function append(stmt,indent,lines) {
  if(ts.isBlock(stmt)) {for(const s of stmt.statements) append(s,indent,lines);return;}
  if(ts.isIfStatement(stmt)) {
    lines.push(indent+"if "+expr(stmt.expression)+" then");
    append(stmt.thenStatement,indent+"  ",lines);
    if(stmt.elseStatement) {lines.push(indent+"else");append(stmt.elseStatement,indent+"  ",lines);}
    return;
  }
  if(ts.isVariableStatement(stmt)) {
    const v=stmt.declarationList.declarations[0];
    assert.equal(v.name.text,"escapedRoot");
    assert.ok(v.initializer.getText().startsWith("searchPath.replace("));
    return;
  }
  const e=stmt.expression;
  if(ts.isBinaryExpression(e)) {
    assert.equal(e.getText(),'effectivePattern = `${escapedRoot}/${effectivePattern}`');
    lines.push(indent+'effective := x.escapedRoot ++ "/" ++ effective');return;
  }
  assert.equal(e.expression.getText(),"args.push");
  lines.push(indent+"args := args ++ ["+e.arguments.map(expr).join(", ")+"]");
}
for(const [name,suffix,tool] of [["grep","Grep","rg"],["find","Find","fd"]]) {
  const tree=source("coding-agent/src/core/tools/"+name+".ts");
  const definition=decl(tree,"create"+suffix+"ToolDefinition");
  const ensure=only(definition,n=>ts.isCallExpression(n)&&n.expression.getText()==="ensureTool");
  assert.equal(ensure.arguments[0].text,tool);
  const args=only(definition,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="args");
  const spawn=only(definition,n=>ts.isCallExpression(n)&&n.expression.getText()==="spawn");
  assert.equal(spawn.arguments[0].getText(),tool+"Path");
  assert.equal(spawn.arguments[1].getText(),"args");
  const opts=Object.fromEntries(spawn.arguments[2].properties.map(p=>[p.name.text,p.initializer.getText()]));
  assert.deepEqual(opts,name==="grep"?{cwd:'isDirectory ? searchPath : undefined',stdio:'["ignore", "pipe", "pipe"]'}:{stdio:'["ignore", "pipe", "pipe"]'});
  gen.push("def "+name+"Argv (x : Operands) : List String := Id.run do",
    "  let mut args := ["+args.initializer.elements.map(expr).join(", ")+"]");
  if(name==="find") gen.push("  let mut effective := x.pattern");
  const statements=args.parent.parent.parent.statements;
  for(const stmt of statements) {
    if(stmt.pos<=args.pos || stmt.end>=spawn.end) continue;
    // Statements defining the delivered operands are handled by the caller.
    // Select all array mutations, including the enclosing branch and both arms.
    if(/\bargs\b/.test(stmt.getText())) append(stmt,"  ",gen);
  }
  gen.push("  return args");
}
const manager=source("coding-agent/src/utils/tools-manager.ts");
const configs=decl(manager,"TOOLS").initializer;
for(const prop of configs.properties) {
  const conf=Object.fromEntries(prop.initializer.properties.map(p=>[p.name.text,p.initializer]));
  const aliases=conf.systemBinaryNames?.elements.map(n=>n.text)??[conf.binaryName.text];
  gen.push("def "+prop.name.text+"Aliases : List String := ["+aliases.map(q).join(", ")+"]");
}
fs.writeFileSync(path.join(out,"PiSearchSource.lean"),gen.concat("end HarnessSecurity.PiSearchSource","").join("\n"));
