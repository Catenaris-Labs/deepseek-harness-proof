// Exercise the pinned automatic prompt discovery, reload suffix, session
// rebuild and final section builder with deterministic filesystem observations.
const assert = require("node:assert/strict");
const path = require("node:path").posix;
const [compiler, root, out] = process.argv.slice(2);
const {ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, load, methods, declarations} = require("./source-fixture.cjs")(compiler, root);
const {literal, oracle} = require("./oracle.cjs");
const checks = oracle(out, "PiPromptFilesObservations", "PiPromptFiles");
const core = name => file("coding-agent/src/core/" + name + ".ts");
const loader = core("resource-loader");
const session = core("agent-session");
const prompt = core("system-prompt");
const stripBom = load(declarations(file("coding-agent/src/utils/text.ts"), ["splitBom", "stripBom"]), "stripBom");
const normalize = load(declarations(prompt, ["normalizeBuildSystemPromptOptions"]), "normalizeBuildSystemPromptOptions");
const build = load(declarations(prompt, ["buildRules", "buildSystemPromptSections"]), "buildSystemPromptSections", {
  normalizeBuildSystemPromptOptions: normalize, getReadmePath: () => "", getDocsPath: () => "", getExamplesPath: () => ""
});
const builtin = only(decl(prompt, "buildSystemPromptSections"), node =>
  ts.isBinaryExpression(node) && node.left.getText() === "promptSections.preamble" &&
  ts.isStringLiteral(node.right)).right.text;
const Session = methods(session, ["_rebuildSystemPrompt"], {normalizeBuildSystemPromptOptions: normalize});
const statements = decl(loader, "reload").body.statements;
const first = decl(decl(loader, "reload"), "systemPromptSource").parent.parent;
assert.ok(statements.includes(first));
const suffix = statements.slice(statements.indexOf(first)).map(s => s.getText()).join("\n");
const cwd = "/project", agentDir = "/global";
const states = ["absent", "vanished", "failed", "empty", "bom", "body"];
function sample(dir, name, state) {
  const filePath = path.join(dir, name);
  const body = {empty: "", bom: "\uFEFF\uFEFFtext", body: filePath + " 文本"}[state];
  return {path: filePath, discovered: state !== "absent", exists: state !== "vanished", body};
}
const asFile = f => "(⟨" + [literal(f.path), f.discovered, f.exists,
  f.body === undefined ? "none" : "(some " + literal(f.body) + ")"].join(", ") + "⟩ : PiPromptFiles.FileView)";
const pair = (system, append) => "⟨" + asFile(system) + ", " + asFile(append) + "⟩";
function fixture(trusted, project, globalFiles) {
  const all = new Map([...project, ...globalFiles].map(f => [f.path, f]));
  const probes = new Set();
  const existsSync = p => {
    const f = all.get(p);
    assert.ok(f);
    if (!trusted) assert.ok(!p.startsWith(cwd + "/"));
    if (probes.has(p)) return f.exists;
    probes.add(p);
    return f.discovered;
  };
  const readFileSync = p => {
    const f = all.get(p);
    assert.ok(f.exists && f.discovered);
    if (f.body === undefined) throw Error("fixture read failure");
    return f.body;
  };
  const resolvePromptInput = load(declarations(loader, ["resolvePromptInput"]), "resolvePromptInput", {
    existsSync, readFileSync, stripBom, chalk: {yellow: x => x}, console: {error() {}}
  });
  const Loader = methods(loader, ["discoverSystemPromptFile", "discoverAppendSystemPromptFile",
    "getSystemPrompt", "getAppendSystemPrompt"], {CONFIG_DIR_NAME: ".pi", join: path.join, existsSync});
  const instance = Object.assign(new Loader(), {cwd, agentDir, settingsManager: {isProjectTrusted: () => trusted},
    getSkills: () => ({skills: []}), getAgentsFiles: () => ({agentsFiles: []})});
  load("function finishReload() {" + suffix + "}", "finishReload",
    {resolvePromptInput, existsSync, resolvePath: path.resolve}).call(instance);
  const current = Object.assign(new Session(), {_resourceLoader: instance, _cwd: cwd,
    _toolRegistry: new Map(), _hiddenDeclarations: [], _toolPromptGuidelines: new Map()});
  current._rebuildSystemPrompt([]);
  return current._baseSystemPromptOptions;
}
async function run() {
  const requests = require("./pi-prompt-request-compare.cjs")({compiler,root,out,file,load,methods,declarations,
    ts,session,prompt,normalize,build,builtin});
  let index = 0;
  for (const trusted of [false, true]) {
    for (let p = 0; p < states.length; p++) for (let g = 0; g < states.length; g++) {
      const files = (dir, i, shift) => [sample(dir, "SYSTEM.md", states[i]),
        sample(dir, "APPEND_SYSTEM.md", states[(i + shift) % states.length])];
      const project = files(path.join(cwd, ".pi"), p, 1);
      const globalFiles = files(agentDir, g, 3);
      const options = fixture(trusted, project, globalFiles);
      const actual = build(options);
      const capture = await requests.observe(options, trusted + " " + pair(...project) + " " + pair(...globalFiles), index);
      if (p === 0 && g === 0) {
        await requests.compareEvidence(options, trusted + " " + pair(...project) + " " + pair(...globalFiles));
      }
      const mixed = await requests.observeMixed(options, trusted + " " + pair(...project) + " " + pair(...globalFiles), index);
      if (!trusted) {
        const other = files(path.join(cwd, ".pi"), (p + 3) % states.length, 2);
        const replay = await requests.observe(fixture(false, other, globalFiles),
          "false " + pair(...other) + " " + pair(...globalFiles), index, capture.history);
        assert.deepEqual(replay.bodies, capture.bodies);
        const mixedOther = await requests.observeMixed(fixture(false, other, globalFiles),
          "false " + pair(...other) + " " + pair(...globalFiles), index);
        assert.deepEqual(mixedOther.bodies, mixed.bodies);
      }
      index++;
      const term = "(PiPromptFiles.sections " + trusted + " " + pair(...project) + " " +
        pair(...globalFiles) + " " + literal(builtin) + ")";
      const codes = s => Array.from(s, c => c.codePointAt(0));
      checks.observe("(" + term + ".preamble.toList.map Char.toNat).toArray", codes(actual.preamble));
      checks.observe("(" + term + ".addendum.toList.map (fun s => (s.toList.map Char.toNat).toArray)).toArray",
        actual.addendum === undefined ? [] : [codes(actual.addendum)]);
    }
  }
  // Identical preamble text still selects the custom branch, removing
  // tools/rules/docs. A BOM-only file resolves to empty and keeps them.
  for (const body of [builtin,"\uFEFF","项目🚀"]) {
    const project = ["SYSTEM.md","APPEND_SYSTEM.md"].map(n => sample(path.join(cwd,".pi"),n,"body"));
    const globalFiles = ["SYSTEM.md","APPEND_SYSTEM.md"].map(n => sample(agentDir,n,"absent"));
    project[0].body = body;
    const options = fixture(true,project,globalFiles);
    const actual = build(options);
    assert.equal(Object.hasOwn(actual,"tools"),body === "\uFEFF");
    await requests.observe(options, "true " + pair(...project) + " " + pair(...globalFiles), index++);
  }
  console.log(checks.write() + " Pi structured prompt and " + requests.finish() + " SDK request observations, " + requests.finishMixed() + " mixed history observations");
}
run().catch(error => {console.error(error); process.exitCode = 1;});
