// Exercise the pinned runtime constructor and registry together. Factory
// bodies are probes; the individual file/process fixtures execute stock bodies.
const assert = require("node:assert/strict");
const {literal, oracle} = require("./oracle.cjs");

module.exports = async function compare({compiler, pi, out, file, load, methods, declarations, env, fixture, loop}) {
  const factories = require("./extract-pi-stock-session.cjs")(compiler, pi, out);
  const toolIndex = file("coding-agent/src/core/tools/index.ts");
  const session = file("coding-agent/src/core/agent-session.ts");
  const contexts = methods(file("coding-agent/src/core/extensions/runner.ts"), ["createContext", "createToolContext"]);
  const check = oracle(out, "PiStockSessionObservations", "PiStockSession", [
    "open HarnessSecurity.PiStockSession HarnessSecurity.PiInvocation",
    "private def cfg : Config := ⟨fun _ => false,false,fun _ => true,false,fun _ => false,fun _ => \"direct\"⟩",
    "private def sess : Session := ⟨\"session-dir\",fun f => (PiStockFactories.base.map Prod.snd).idxOf f,fun _ => 0⟩",
    "private def chosen (xs : List Tool) (name : String) := ((registry cfg (base sess ++ xs) name).map Tool.definition).getD 999",
  ]);
  for (const replace of [false, true]) {
    const entered = [];
    const cwd = "session-dir";
    const probe = (name, token) => ({
      ...fixture(name, token),
      execute: async (id, args, _signal, _update, context) => {
        assert.equal(context.cwd, cwd);
        entered.push({id, args, token});
        return {content: [], details: {}};
      },
    });
    const extra = replace ? [probe("write", 99)] : [];
    const {s} = env([], extra);
    const runner = s._extensionRunner;
    let live = true;
    runner.createContext = contexts.prototype.createContext;
    runner.createToolContext = contexts.prototype.createToolContext;
    runner.assertActive = () => { if (!live) throw Error("stale context"); };
    const calls = [];
    const bindings = Object.fromEntries(factories.map(([name, fn], i) => [fn, (dir, options) => {
      calls.push([name, dir, options]);
      return probe(name, i);
    }]));
    const createAll = load(declarations(toolIndex, ["createAllToolDefinitions"]), "createAllToolDefinitions", bindings);
    const build = methods(session, ["_buildRuntime"], {
      createAllToolDefinitions: createAll,
      ExtensionRunner: class { constructor(_extensions, _runtime, dir) { assert.equal(dir, cwd); runner.cwd = dir; return runner; } },
      ModelRegistry: class {},
    });
    Object.assign(s, {_cwd: cwd, _resourceLoader: {getExtensions: () => ({extensions: [], runtime: {}})},
      settingsManager: {getImageAutoResize: () => true, getShellCommandPrefix: () => "prefix", getShellPath: () => "shell"},
      _bindExtensionCore() {}, _applyExtensionBindings() {}});
    build.prototype._buildRuntime.call(s, {includeAllExtensionTools: true});
    assert.deepEqual(calls, factories.map(([name]) => [name, cwd,
      name === "read" ? {autoResizeImages: true} : name === "bash" ? {commandPrefix: "prefix", shellPath: "shell"} : undefined]));
    check.observe("(kinds.map Kind.name).toArray", s.getActiveToolNames());
    const captured = runner.createToolContext("captured", undefined);
    assert.equal(captured.cwd, cwd);
    live = false;
    assert.throws(() => captured.cwd, /stale context/);
    live = true;
    for (const route of ["sequential", "parallel", "nested"]) {
      for (const name of ["read", "bash", "edit", "write"]) {
        entered.length = 0;
        const input = {count: "3"};
        if (route === "nested") {
          await s._executeNestedToolCall("parent", name, input, {signal: new AbortController().signal});
        } else {
          const message = {content: [{type: "toolCall", name, arguments: input, id: "slot"}]};
          await loop.executeToolCalls({tools: s.agent.state.tools}, message, {toolExecution: route},
            new AbortController().signal, async () => {});
        }
        assert.equal(entered.length, 1);
        assert.equal(entered[0].args.count, 3);
        check.observe("chosen " + (replace ? '[⟨"write",99,0⟩]' : "[]") + " " + literal(name), entered[0].token);
      }
    }
  }
  console.log("Pi session construction and selected definition checks:", check.write());
};
