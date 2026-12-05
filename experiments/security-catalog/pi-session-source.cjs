const assert = require("node:assert/strict");
module.exports = function sessionSource(compiler, pi) {
  const { file, load, methods, declarations } = require("./source-fixture.cjs")(compiler, pi);
  const source = file("coding-agent/src/core/session-manager.ts");
  const helpers = file("coding-agent/src/core/messages.ts");
  const helperNames = ["createCustomMessage", "createBranchSummaryMessage", "createCompactionSummaryMessage"];
  const helpersEnv = Object.fromEntries(helperNames.map(name => [name, load(declarations(helpers, [name]), name)]));
  const names = ["buildEntryIndex", "buildSessionPath", "getSessionContextSettings",
    "sessionEntryToContextMessages", "buildContextEntries", "projectContextEntry", "buildSessionProjection"];
  const code = names.map(name => {
    const defs = source.statements.filter(s => s.name?.text === name);
    assert.equal(defs.length, 1, name);
    return defs[0].getText();
  }).join("\n");
  const api = load(code, "({buildContextEntries,buildSessionProjection,sessionEntryToContextMessages})", helpersEnv);
  return { methods, source, api, load, declarations };
};
