// Lower the pinned record tags, allowlists, rejection constructors and message
// arguments into pure LemmaScript. Heap traversal and JS object order live in Lean.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,write}) {
  const local = dsh("credentials/credentials-local/src/index.ts");
  const api = dsh("credentials/credentials/src/index.ts");
  const fn = name => decl(local,name);
  const code = [];
  function throws(node) {
    const found=[];
    function visit(n){if(ts.isThrowStatement(n)) found.push(n.expression); ts.forEachChild(n,visit);}
    visit(node);return found;
  }
  function template(n,subst={}) {
    const params = new Set(), pieces = [JSON.stringify(n.head.text)];
    for (const span of n.templateSpans) {
      const p = span.expression.getText(), v = subst[p] ?? p;
      if (!v.startsWith('"')) params.add(v);
      pieces.push(v,JSON.stringify(span.literal.text));
    }
    return {params:[...params],body:pieces.join(" + ")};
  }
  function emit(tag,node,subst) {
    const t = template(node.arguments[0],subst);
    code.push("function rec"+tag+"Class(): string { return "+JSON.stringify(node.expression.getText())+"; }",
      "function rec"+tag+"("+t.params.map(p=>p+": string").join(",")+"): string { return "+t.body+"; }");
  }
  function group(name,tags,subst={}) {
    const messages=throws(fn(name));assert.equal(messages.length,tags.length);
    messages.forEach((n,i)=>emit(tags[i],n,subst));
  }
  group("parseRecord",["NotMap","BadKey","NoPayload","NoKind","UnknownKind"],{"JSON.stringify(kind)":"encoded"});
  group("parseRecordEnv",["BadEnv","BadEnvValue"]);
  group("assertFields",["UnknownField"]);
  group("assertJsonValue",["Nonfinite","Cycle","Unsupported"],{where:"location"});
  group("asSection",["Section"],{name:'"records"'});
  const pattern=decl(api,"KEY_SEGMENT_PATTERN").initializer;
  assert.equal(pattern.getText(),"/^[a-z][a-z0-9-]*$/");
  emit("Address",throws(decl(api,"parseCredentialKey"))[0],{value:"address"});
  emit("Segment",throws(decl(api,"credentialKey"))[0],{"String(KEY_SEGMENT_PATTERN)":JSON.stringify(pattern.getText())});
  const record = fn("parseRecord").body.statements;
  for(const [idx,id] of [[3,"Api"],[4,"Grant"]]){
    const branch=record[idx], pred=branch.expression;
    assert.equal(pred.left.getText(),"kind");
    const args=branch.thenStatement.statements[0].expression.arguments;
    code.push("function rec"+id+"Tag(): string { return "+pred.right.getText()+"; }",
      "function rec"+id+"Fields(): string[] { return "+args[2].getText()+"; }");
  }
  const grant = only(fn("parseRecord"),n=>ts.isCallExpression(n)&&n.expression.getText()==="assertJsonValue");
  const mutation = only(fn("modifyRecord"),n=>ts.isCallExpression(n)&&n.expression.getText()==="assertJsonValue");
  for(const [name,c] of [["Read",grant],["Write",mutation]]){
    assert.equal(c.arguments[2].getText(),"new Set()");
    const t=template(c.arguments[0]);code.push("function rec"+name+"Location("+t.params.map(p=>p+": string").join(",")+"): string { return "+t.body+"; }");
  }
  const graph=fn("assertJsonValue").body.statements;
  assert.equal(graph[2].thenStatement.statements[0].expression.getText(),"seen.has(value)");
  const children=graph[2].thenStatement.statements[1].thenStatement.statements;
  assert.deepEqual(children.slice(0,3).map(s=>s.getText()),["seen.add(value)",
    "for (const nested of Object.values(value)) assertJsonValue(where, nested, seen)","seen.delete(value)"]);
  code.push("function recPlain(ordinary: boolean, array: boolean): boolean { return "+
    graph[2].thenStatement.statements[1].expression.getText().replace("Object.getPrototypeOf(value) === Object.prototype","ordinary").replace("Array.isArray(value)","array")+"; }");
  write(code.join("\n")+"\n");
};
