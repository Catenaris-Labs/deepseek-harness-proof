// Pin the parser, exchange, provider and object predicate as one source slice.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const [compiler, pi, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
function pinned(name, hash) {
  const bytes = fs.readFileSync(path.join(pi, "packages/mcp/src", name + ".ts"));
  assert.equal(createHash("sha256").update(bytes).digest("hex"), hash, name);
  return parse(bytes.toString());
}
const types = pinned("oauth/types", "7371f37257e886e09010f43e05e7db5872a4c6a852e7cfb8310397401239f63b");
const flow = pinned("oauth/flow", "3dc2a411b48627370cf55fe274e92a24334fcd9524939c2944ed84c500dd33fe");
const provider = pinned("oauth/provider", "e2eda770cab15680b71a5f995aeff18872090881ad62bc0ed86dc55f2eb75f22");
pinned("oauth/client-settings", "53b1ed8d2739bb212931357c2ee6e7b20656dd62cd13902b99db344908af6e34");
pinned("protocol/jsonrpc", "64072c5acae189c5d98878dab45be7ee09c3c0910ddbfe50125c342f96b952d9");
const src = [];
function project(name, args, expr, substitutions) {
  for (const [from, to] of substitutions) {
    assert.ok(expr.includes(from), from);
    expr = expr.replace(from, to);
  }
  src.push("function " + name + "(" + args + "): boolean { return " + expr + "; }");
}
project("mrfAbsent", "missing: boolean, nil: boolean, emptyText: boolean",
  decl(types, "absent").body.statements[0].expression.getText(),
  [["value === undefined","missing"], ["value === null","nil"], ['value === ""',"emptyText"]]);
project("mrfInvalidRequired", "text: boolean, emptyText: boolean",
  decl(types, "requiredString").body.statements[0].expression.getText(),
  [['typeof value !== "string"',"!text"], ["value.length === 0","emptyText"]]);
const err = only(decl(flow, "tokenRequest"), n => ts.isIfStatement(n) && n.expression.getText().includes("value.error"));
project("mrfResponseError", "object: boolean, textError: boolean", err.expression.getText(),
  [["isObject(value)","object"], ['typeof value.error === "string"',"textError"]]);
const fallback = decl(flow,"withScope").body.statements[0].expression.condition;
project("mrfInheritScope", "missing: boolean, previous: boolean", fallback.getText(),
  [["tokens.scope === undefined","missing"], ["&& scope","&& previous"]]);
fs.writeFileSync(path.join(out, "PiMcpRefreshProgram.ts"), src.join("\n") + "\n");
require("./extract-pi-mcp-recovery.cjs")({flow,provider,ts,decl,only,out});
