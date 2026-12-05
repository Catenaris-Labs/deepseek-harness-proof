// Reuse the loaded file fixture from pi-prompt-files-compare. Each expected
// message is read from the pinned SDK's serialized Fetch request, offline.
const assert = require("node:assert/strict");
const {oracle} = require("./oracle.cjs");
const dependency = require("./pi-transport-dependency.cjs");
module.exports = function requestFixture({compiler, root, out, file, load, methods, declarations, ts,
  session, prompt, normalize, build, builtin}) {
  const ai = name => file("ai/src/" + name + ".ts");
  const get = (tree,names,env={}) => load(declarations(tree,names), "({" + names.join(",") + "})", env);
  function moduleExports(tree, env) {
    const code = tree.statements.filter(n => !ts.isImportDeclaration(n)).map(n => n.getText()).join("\n");
    return load(code, "exports", env);
  }
  const bindings = {};
  for (const name of ["utils/text","utils/transcript","utils/sanitize-unicode","api/transform-messages"]) {
    Object.assign(bindings, moduleExports(ai(name), bindings));
  }
  Object.assign(bindings, get(ai("models"), ["EXTENDED_THINKING_LEVELS","getSupportedThinkingLevels","clampThinkingLevel"]));
  Object.assign(bindings, get(ai("api/simple-options"), ["resolveSamplingParams"], bindings));
  const adapter = ai("api/openai-completions");
  const native = get(adapter, ["buildParams","convertMessages","detectCompat","getCompat","getCompatCacheControl",
    "resolveThinkingTokenBudgetField","resolveClampedThinkingBudget","hasToolHistory"], bindings);
  const catalog = name => file("ai/catalog/" + name + ".ts");
  const catalogBindings = {...get(catalog("define"), ["defineProvider","mergeCompat"]),
    ...get(catalog("families/deepseek"), ["DEEPSEEK_COMPAT","DEEPSEEK_V4_THINKING_LEVEL_MAP","DEEPSEEK_V4_FLASH_THINKING_LEVEL_MAP"])};
  const provider = moduleExports(catalog("providers/deepseek"), catalogBindings).default;
  const models = provider.models();
  for (const m of models) {
    m.compat = {...provider.compat[m.api], ...m.compat};
    provider.finalize(m);
  }
  const Session = methods(session, ["_preparePromptAndToolLoadout","_installAgentNextTurnRefresh"], {
    ...bindings, ...get(prompt, ["diffSystemPromptSections"]), buildSystemPromptSections:build,
    normalizeBuildSystemPromptOptions:normalize
  });
  const defs = [];
  const checks = oracle(out,"PiPromptRequestObservations","PiPromptRequest",defs);
  const val = JSON.stringify;
  const fields = entries => "[" + entries.map(([k,v]) => "(" + val(k) + "," + val(v) + ")").join(",") + "]";
  // These reference values come from a clean stock prompt with neither file
  // selected; no provider output or per-case desired sections enter the model.
  const baseline = build({cwd:"/project",selectedTools:[]});
  const defaults = ["tools","rules","docs"].map(k => [k,baseline[k]]);
  defs.push("private def opts : PiPromptRequest.Context := ⟨" + val(builtin) + "," + fields(defaults) +
    "," + fields([["cwd",baseline.cwd]]) + "⟩");
  const entry = m => m.role === "user" ? ".user" :
    '(.systemMsg ' + val(m.content) + " [" + Object.entries(m.sections).map(([k,v]) =>
      "(" + val(k) + "," + (v === null ? "none" : "(some "+val(v)+")") + ")").join(",") + "])";
  const sys = (content,sections) => ({role:"system",content,sections,timestamp:1});
  const usr = {role:"user",content:"fixed request",timestamp:2};
  require(dependency(root,"undici")).install();
  const {OpenAI} = require(dependency(root,"openai"));
  let received;
  let serialized;
  const client = new OpenAI({apiKey:"offline-fixture",baseURL:"https://api.deepseek.com",maxRetries:0,
    fetch:async (url, init) => {
      assert.equal(new URL(url).pathname,"/chat/completions");
      serialized = init.body;
      received = JSON.parse(serialized).messages;
      return new Response("data: [DONE]\n\n",{headers:{"content-type":"text/event-stream"}});
    }});
  async function observe(options, term, index, prior) {
    const desired = build(options);
    const histories = [[],[usr],[sys("old", {addendum:"old appendix",preamble:"old intro",previous:"remove"}) ,usr],
      [sys("first",{preamble:"once",addendum:"one"}),usr,sys("later",{addendum:null}),sys("",{addendum:"two"})],
      [sys("",desired),usr]];
    const history = prior ?? histories[index % histories.length];
    const bodies = [];
    const current = Object.assign(new Session(), {_hiddenDeclarations:[],_baseSystemPromptOptions:options,
      agent:{state:{tools:[]}},_applyToolLoadout:()=>[],getActiveToolNames:()=>[],
      _compactBeforeNextAssistantResponse:async ctx=>ctx});
    current._installAgentNextTurnRefresh();
    const snapshot = await current.agent.prepareNextTurnWithContext({context:{messages:history}});
    const transcript = [...snapshot.context.messages, ...(snapshot.messages ?? [])];
    const hist = "[" + history.map(entry).join(",") + "]";
    for (const m of models) {
      const compat = native.getCompat(m);
      assert.equal(compat.supportsDeveloperRole, false);
      const context = bindings.resolveTranscript({messages:transcript}, compat.supportsMidConvoSystemMessages);
      const params = native.buildParams(m, context, undefined, compat, "none", new Map());
      received = undefined;
      await client.chat.completions.create(params);
      bodies.push(serialized);
      assert.ok(received.every(x => ["system","user"].includes(x.role)));
      const observed = received.filter(x => x.role === "system").map(x => x.content);
      checks.observe("PiPromptRequest.request "+val(m.id)+" "+hist+" "+term+" opts == ["+
        observed.map(x=>val(x)).join(",")+"]",true);
    }
    return {history,bodies};
  }
  return {observe,finish:()=>checks.write()};
};
