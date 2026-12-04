// Project the pinned capability decision to LemmaScript. The ordered Map/Set
// replay and the two paths through resolveTranscript are modeled in PiTranscript.
const assert = require("node:assert/strict");
module.exports = function transcriptProgram({pi,decl}) {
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
  return "function piTranscriptSupport(" + args.map(name=>name+": boolean").join(",") +
    "): string {if (" + locals(early.expression) + ") return " + early.thenStatement.expression.getText() +
    "; return " + locals(fallback.expression) + ";}\n";
};
