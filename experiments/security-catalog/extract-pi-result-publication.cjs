const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { createHash } = require("node:crypto");

// Lower the stock result constructor and the two awaited deliveries of its
// object. Each optional JS field disappears on serialization when undefined.
module.exports = function extract(compiler, pi, out) {
  const { ts, parse, decl, only } = require("../lemmascript-catalog/source.cjs")(compiler);
  function tree(key) {
    const data = fs.readFileSync(path.join(pi, key));
    assert.equal(createHash("sha256").update(data).digest("hex"), require("./sources.json")["pi:" + key]);
    return parse(data.toString());
  }
  const loop = tree("packages/agent/src/agent-loop.ts");
  const session = tree("packages/coding-agent/src/core/agent-session.ts");
  const object = decl(loop, "createToolResultMessage").body.statements[0].expression;
  const required = new Map([
    ['"toolResult"', 'toJson "toolResult"'], ["finalized.toolCall.id", "toJson id"],
    ["finalized.toolCall.name", "toJson name"], ["finalized.isError", "toJson failed"],
    ["finalized.result.content ?? []", "content"], ["Date.now()", "toJson stamp"]
  ]);
  const optional = new Map([["finalized.result.details", "details"], ["finalized.result.usage", "usage"]]);
  function entry(key, value) { return "(" + JSON.stringify(key) + "," + value + ")"; }
  const chunks = object.properties.map(field => {
    if (ts.isSpreadAssignment(field)) {
      const branch = field.expression.expression;
      assert.ok(ts.isConditionalExpression(branch));
      assert.equal(branch.condition.getText(), "finalized.durationMs === undefined");
      assert.equal(branch.whenTrue.getText(), "{}");
      const [duration] = branch.whenFalse.properties;
      assert.equal(duration.initializer.getText(), "finalized.durationMs");
      return "(duration.map (fun d => " + entry(duration.name.text,"toJson d") + ")).toList";
    }
    const expr = field.initializer.getText(), key = field.name.text;
    if (required.has(expr)) return "[" + entry(key, required.get(expr)) + "]";
    assert.ok(optional.has(expr), expr);
    return "(" + optional.get(expr) + ".map (fun v => " + entry(key,"v") + ")).toList";
  });
  const publisher = decl(loop, "emitToolResultMessage");
  const schedule = publisher.body.statements.map(stmt => {
    assert.ok(ts.isAwaitExpression(stmt.expression));
    const call = stmt.expression.expression;
    assert.equal(call.expression.getText(), publisher.parameters[1].name.text);
    const fields = Object.fromEntries(call.arguments[0].properties.map(p => [p.name.text,p.initializer]));
    assert.equal(fields.message.getText(), publisher.parameters[0].name.text);
    assert.ok(ts.isStringLiteral(fields.type));
    return fields.type.text;
  });
  const handler = only(session, n => ts.isPropertyDeclaration(n) && n.name.getText() === "_handleAgentEvent");
  const take = decl(handler,"summary").initializer;
  assert.equal(take.expression.getText(), "this._nestedToolCalls.takeRecord");
  const sourceKey = take.arguments[0];
  assert.equal(sourceKey.expression.getText(), "message");
  const append = only(handler,n => ts.isCallExpression(n) && n.expression.getText() === "this.sessionManager.appendMessage");
  assert.equal(append.arguments[0].getText(), "event.message");
  const body = [
    "import Lean.Data.Json", "namespace HarnessSecurity.PiResultData", "open Lean",
    "def result (id name : String) (content : Json) (details usage : Option Json)",
    "    (failed : Bool) (duration : Option Nat) (stamp : Nat) := ",
    "  let content := if content == .null then Json.arr #[] else content",
    "  Json.mkObj (" + chunks.join(" ++ ") + ")",
    "def schedule : List String := " + JSON.stringify(schedule),
    "def lookupField := " + JSON.stringify(sourceKey.name.text),
    "end HarnessSecurity.PiResultData"
  ];
  fs.writeFileSync(path.join(out,"PiResultData.lean"), body.join("\n") + "\n");
};
