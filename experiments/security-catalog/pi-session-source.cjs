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
  function openRuntime(bindings) {
    const decls = ["CURRENT_SESSION_VERSION","SESSION_READ_BUFFER_SIZE","SESSION_HEADER_READ_BUFFER_SIZE",
      "MAX_SESSION_HEADER_SCAN_BYTES","SessionHeaderScanLimitError","parseSessionEntryLine","loadEntriesFromFile",
      "parseSessionHeaderCandidate","readSessionHeader","getSessionHeaderCwd","getDefaultSessionDirPath",
      "generateId","migrateV1ToV2","migrateV2ToV3","migrateToCurrentVersion","SessionManager"];
    return load(declarations(source,decls),"({SessionManager,loadEntriesFromFile})",{...api,...bindings});
  }
  return { methods, source, api, load, declarations, openRuntime };
};
