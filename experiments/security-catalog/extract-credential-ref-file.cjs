// Lower parseRefs' ordered guards, constructor tags and diagnostic arguments.
// JS OwnProperty enumeration after the locked YAML decode is a boundary input.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,dshRoot,parseSource,decl,only,write}) {
  const local = dsh("credentials/credentials-local/src/index.ts");
  const api = dsh("credentials/credentials/src/index.ts");
  const parse = decl(local,"parseRefs").body.statements;
  const loop = parse[1];
  assert.ok(ts.isForOfStatement(loop));
  assert.equal(loop.expression.getText(),"Object.entries(asSection(section, 'refs', filename))");
  assert.equal(loop.initializer.getText(),"const [key, value]");
  const [brand,type,empty,store] = loop.statement.statements;
  assert.equal(brand.getText(),"credentialRef(key)");
  assert.equal(store.getText(),"entries.set(key, value)");
  assert.equal(parse[2].expression.getText(),"entries");
  function failure(stmt) {
    const ctor = only(stmt,ts.isThrowStatement).expression;
    assert.ok(ts.isNewExpression(ctor));
    const t = ctor.arguments[0];
    const pieces = [JSON.stringify(t.head.text)];
    for (const span of t.templateSpans) {
      const v = span.expression.getText();
      assert.ok(["key","filename","name","value","String(REF_PATTERN)"].includes(v));
      const expr = v === "String(REF_PATTERN)" ? JSON.stringify(decl(api,"REF_PATTERN").initializer.getText()) :
        v === "name" ? '"refs"' : v === "value" ? "key" : v;
      pieces.push(expr,JSON.stringify(span.literal.text));
    }
    return [ctor.expression.getText(),pieces.join(" + ")];
  }
  const writer = decl(local,"write");
  const lock = only(writer,n=>ts.isCallExpression(n) && n.expression.getText()==="withFileLock");
  const ops = lock.arguments[1].body.statements;
  assert.equal(ops[0].getText(),"await this.reconcileFromDisk()");
  assert.equal(decl(writer,"existing").initializer.getText(),"this.values.get(ref)");
  assert.equal(decl(writer,"nextText").initializer.getText(),"renderRef(this.text, ref, value)");
  assert.ok(ts.isAwaitExpression(ops[4].expression) && ops[4].expression.expression.expression.getText()==="writeFileAtomic");
  const enqueued = decl(local,"enqueue").body.statements;
  assert.equal(decl(local,"enqueue").body.statements.at(-1).getText(),"return task");
  assert.equal(enqueued[0].declarationList.declarations[0].initializer.getText(),"this.operations.then(operation)");
  const section = decl(local,"asSection").body.statements;
  assert.equal(section[0].expression.getText(),"section === undefined || section === null");
  assert.equal(section[1].expression.getText(),"typeof section !== 'object' || Array.isArray(section)");
  const ref = decl(api,"credentialRef").body.statements[0];
  assert.equal(ref.expression.getText(),"!isCredentialRefName(value)");
  assert.equal(decl(api,"REF_PATTERN").initializer.getText(),"/^[A-Za-z_][A-Za-z0-9_]*$/");
  const guard = (s,from,to) => {
    const code = s.expression.getText();assert.ok(code.includes(from));return code.replace(from,to);
  };
  const cases = [["Section",section[1]],["Name",ref],["Type",type],["Empty",empty]];
  const code = cases.flatMap(([tag,stmt])=>{
    const [cls,msg] = failure(stmt);
    const args = tag === "Name" ? "key: string" : tag === "Section" ? "filename: string" : "key: string, filename: string";
    return ["function rf"+tag+"Class(): string { return "+JSON.stringify(cls)+"; }",
      "function rf"+tag+"Message("+args+"): string { return "+msg+"; }"];
  });
  code.push("function rfClassify(valid: boolean, tag: string, size: number): string { return !valid ? 'name' : "+
    guard(type,"typeof value","tag")+" ? 'type' : "+guard(empty,"value.length","size")+" ? 'empty' : 'ok'; }");
  // The YAML document tree retains aliases and explicit null scalars even
  // when toJS exposes a mapping or null. Pin the actual CJS edit path.
  const fs = require("node:fs"), path = require("node:path");
  const req = require("node:module").createRequire(path.join(dshRoot,"packages/credentials/credentials-local/package.json"));
  const yaml = process.env.DSH_YAML_ROOT || path.dirname(req.resolve("yaml/package.json"));
  assert.equal(req(path.join(yaml,"package.json")).version,"2.9.0");
  const pinned = (name,hash) => {
    const bytes = fs.readFileSync(path.join(yaml,"dist",name+".js"));
    assert.equal(require("node:crypto").createHash("sha256").update(bytes).digest("hex"),hash);
    return parseSource(bytes.toString());
  };
  const document = pinned("doc/Document","9bc1c9a56de3902d554e77193125b6aadcfaec743073b3417b22c95a8f7d7923");
  const collections = pinned("nodes/Collection","e2d3ffdc9a997774602e72b296fba641558bc7355c9f12a3ee0502fb1e541306");
  const render = decl(local,"renderRef");
  for (const name of ["setIn","deleteIn"]) {
    const edit = decl(collections,name);
    assert.ok(decl(document,name).body.getText().includes("this.contents."+name+"(path"));
    const error = only(edit,ts.isThrowStatement).expression.arguments[0];
    assert.deepEqual(error.templateSpans.map(x=>x.expression.getText()),["key","rest"]);
    const lit = t => JSON.stringify(t.text);
    code.push("function rf"+(name==="setIn"?"Set":"Delete")+"PathError(ref: string): string { return "+
      [lit(error.head),'"refs"',lit(error.templateSpans[0].literal),"ref",lit(error.templateSpans[1].literal)].join(" + ")+"; }");
  }
  assert.ok(render.body.getText().includes("document.setIn(['refs', ref], value)"));
  assert.ok(decl(local,"deleteSectionEntry").body.getText().includes("document.deleteIn([section, key])"));
  write(code.join("\n")+"\n");
};
