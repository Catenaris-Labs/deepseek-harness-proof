// Project the pinned capability decision to LemmaScript. The ordered Map/Set
// replay and the two paths through resolveTranscript are modeled in PiTranscript.
const assert = require("node:assert/strict");
module.exports = function transcriptProgram({pi,decl,only,ts}) {
  const shared = pi("ai/src/api/openai-responses-shared.ts");
  const compact = node => node.getText().replace(/\s+/g,"");
  const render = decl(shared,"renderResponsesTranscript").body.statements;
  assert.equal(compact(render[0]),"constnormalizedContext=resolveTranscript(context,options?.supportsMidConvoSystemMessages);");
  assert.ok(render.some(s=>compact(s)==="consttranscriptTools=resolveTranscriptTools(normalizedContext.messages,toolSupport);"));
  assert.equal(compact(render.at(-1)),"return{input:messages,requestTools:transcriptTools.requestTools,requestEffortBaseline};");
  assert.equal(compact(decl(shared,"prepareResponsesPrompt").body.statements.at(-1)),
    "return{input,requestTools:convertResponsesTools(requestTools,options?.toolOptions),requestEffortBaseline};");
  const support = decl(shared,"getResponsesToolSupport");
  const [early,fallback] = support.body.statements;
  assert.equal(support.body.statements.length,2);
  const locals = node => node.getText().replaceAll("options.","");
  const args = ["supportsMidConvoSystemMessages","supportsAdditionalTools","supportsToolSearch"];
  const constrained = pi("ai/src/api/constrained-sampling.ts");
  const list = decl(constrained,"UNSUPPORTED_STRICT_SCHEMA_KEYS").initializer.expression.elements;
  assert.ok(list.length && list.every(n=>typeof n.text==="string"));
  const blocklist = "function piUnsupportedSchemaKeys(): string[] {return " +
    JSON.stringify(list.map(n=>n.text)) + ";}\n";
  const compiler = decl(constrained,"makeJsonSchemaNodeStrict");
  function branch(name,needle,inputs) {
    const test = only(compiler,n=>ts.isIfStatement(n)&&compact(n.expression).includes(needle)).expression;
    let expr = compact(test);
    for(const [source,local] of inputs) expr=expr.replace(source,local);
    const args=inputs.map(([,local])=>local.replace("!","")+": boolean").join(",");
    assert.match(expr,/^[a-zA-Z!&|()]+$/);
    return "function "+name+"("+args+"): boolean {return "+expr+";}\n";
  }
  const untyped = branch("piSchemaUntyped","schema.type===undefined",[
    ["schema.type===undefined","noType"],["schema.anyOf===undefined","noUnion"],["schema.enum===undefined","noEnum"]]);
  const forbiddenExtra = branch("piSchemaBadExtras","schema.additionalProperties!==undefined",[
    ["schema.additionalProperties!==undefined","!absent"],["schema.additionalProperties!==false","!closed"]]);
  const wrap = branch("piWrapOptional","!required.has(key)",[
    ["required.has(key)","required"],["schemaAllowsNull(property)","nullable"]]);
  return blocklist + untyped + forbiddenExtra + wrap + "function piTranscriptSupport(" + args.map(name=>name+": boolean").join(",") +
    "): string {if (" + locals(early.expression) + ") return " + early.thenStatement.expression.getText() +
    "; return " + locals(fallback.expression) + ";}\n";
};
