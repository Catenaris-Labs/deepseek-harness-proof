const assert = require("node:assert/strict");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {file, load, methods} = require("./source-fixture.cjs")(compiler, root);
const {oracle, literal} = require("./oracle.cjs");
const checks = oracle(out, "DelegationPresetObservations", "DelegationPreset", [
  "open HarnessSecurity.DelegationPreset",
  "def choiceLabel : Selection → Array String | .inherit => #[\"inherit\"] | .named id => #[\"named\",id] | .disabled => #[\"disabled\"] | .refused => #[\"refused\"]",
]);
const {ts, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const selection = file("subagent/tool-subagent/src/preset-selection.ts");
class SelectionError extends Error {
  constructor(message, code) { super(message); this.code = code; }
}
const Selector = load(only(selection, ts.isClassDeclaration).getText(), "SubagentPresetSelection", {SubagentError: SelectionError});
const Registry = methods(file("preset/agent-preset-registry/src/index.ts"), ["retain"], {RemoteError: Error});
const option = (v, convert = String) => v === undefined ? "none" : "(some " + convert(v) + ")";
const list = (arr, convert) => "[" + arr.map(convert).join(",") + "]";
const stock = require(path.resolve(out, "delegation-tools.json"));
for (const group of ["minimal","base","standard","ptc","cordis","absent"]) {
  for (const tool of ["subagent","subagent_fork","other"]) {
    checks.observe("dpStock " + literal(group) + " " + literal(tool), stock.find(r => r.preset === group && r.toolName === tool)?.provider ?? "");
  }
}
for (const allowedAgentPresets of [undefined,[],["standard"],["standard","cordis"]]) {
  for (const agentPreset of [undefined,"standard"]) {
    if (agentPreset && allowedAgentPresets && !allowedAgentPresets.includes(agentPreset)) continue;
    const native = new Selector({agentPreset,allowedAgentPresets});
    const cfg = "({fallback := " + option(agentPreset,literal) + ", choices := " + option(allowedAgentPresets,a => list(a,literal)) + "} : Config)";
    for (const raw of [undefined,null,false,0,[],{},"","standard","cordis","absent"]) {
      let observed;
      try {
        const chosen = native.resolve({agent_preset: raw});
        observed = chosen === undefined ? ["inherit"] : ["named",chosen];
      } catch (err) {
        assert.ok(err instanceof SelectionError);
        assert.ok(["PRESET_SELECTION_DISABLED","PRESET_NOT_ALLOWED"].includes(err.code));
        observed = [err.code === "PRESET_SELECTION_DISABLED" ? "disabled" : "refused"];
      }
      const input = raw === undefined ? ".omitted" : typeof raw === "string" ? "(.text " + literal(raw) + ")" : ".other";
      checks.observe("choiceLabel (select " + cfg + " " + input + ")", observed);
    }
  }
}
async function retention(replacements, final) {
  const records = new Map();
  for (let id = 0; id <= replacements; id++) {
    const generation = final !== "missingGeneration" || id < replacements ? {id:100+id, users:0} : undefined;
    records.set(id, {id, generation});
  }
  const key = "standard";
  const reg = new Registry();
  reg.definitions = new Map([[key,records.get(0)]]);
  reg.diagnostic = async record => {
    if (record.id < replacements) reg.definitions.set(key,records.get(record.id+1));
    else if (final === "removed") reg.definitions.delete(key);
    return final === "broken" ? "invalid" : undefined;
  };
  let observed;
  try {
    const gen = await reg.retain(key);
    assert.equal(gen.users,1);
    observed = [replacements,gen.id];
  } catch (err) {
    assert.ok(["agent-preset/invalid","agent-preset/not-found"].includes(err.message));
    observed = [];
  }
  const attempts = [...records.values()].map(r => {
    const current = r.id < replacements ? r.id+1 : final === "removed" ? undefined : r.id;
    return "{record := some " + r.id + ", current := " + option(current) + ", generation := " + option(r.generation?.id) + ", broken := " + (final === "broken") + "}";
  });
  if (final === "removed") attempts.push("{record := none, current := none, generation := none, broken := false}");
  checks.observe("((retain [" + attempts.join(",") + "]).map (fun p => #[p.1,p.2])).getD #[]", observed);
}
(async () => {
  for (const n of [0,1,2,5]) {
    for (const final of ["healthy","broken","missingGeneration","removed"]) await retention(n,final);
  }
  console.log("Delegation preset observations: " + checks.write());
})().catch(err => { console.error(err); process.exitCode = 1; });
