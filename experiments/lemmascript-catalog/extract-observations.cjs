// Extract the production predicates for a successful bounded GET and the
// reconnect gap bit. Keep the two revisions independent.
const fs = require("node:fs");
const path = require("node:path");
const cp = require("node:child_process");
const [compiler, upstream, output] = process.argv.slice(2);
const {ts, parse, only, decl, pinned} = require("./source.cjs")(compiler);
const file = "packages/api/session-controller/src/media-references.ts";
const original = fs.readFileSync(path.join(__dirname, "../../evidence/baseline/original.rev"), "utf8").trim();
const old = cp.execFileSync("git", ["-C", upstream, "show", original + ":" + file], {encoding: "utf8"});
function redirect(text, name, token, digest) {
  const method = pinned(decl(parse(text), "serveFile"), digest);
  const branch = only(method, n => ts.isIfStatement(n) && n.expression.getText().includes("params.get('v')"));
  const check = branch.expression;
  if (check.left.getText() !== "params.get('v')" || check.right.getText() !== token)
    throw Error("unexpected version comparison");
  // URLSearchParams.get returns null on absence; represent it by undefined
  // here because each version token on the selected GET path is a string.
  return "function " + name + "(requested: string | undefined, version: string): boolean { return requested " +
    check.operatorToken.getText() + " version; }";
}
const ring = parse(fs.readFileSync(path.join(upstream, "packages/jobs/jobs-local/src/ring.ts"), "utf8"));
const read = decl(ring, "readFrom");
const lossy = only(only(read, ts.isReturnStatement), n => ts.isPropertyAssignment(n) && n.name.getText() === "lossy");
const trim = decl(ring, "trim");
const evict = only(trim, ts.isWhileStatement).expression.getText()
  .replace("this.retainedBytes", "retained").replace("this.chunks.length", "count");
const singleton = only(trim, n => ts.isIfStatement(n) && n.expression.getText().includes("single.bytes > cap"));
const advance = only(singleton, n => ts.isBinaryExpression(n) && n.left.getText() === "single.at");
if (advance.operatorToken.getText() !== "+=" || advance.right.getText() !== "single.bytes - tail.bytes")
  throw Error("review oversized-chunk offset adjustment");
const src = [
  redirect(old, "oldRedirect", "info.version", "c071c51d77499a389cafbdff19f17afd060dbf94a21ee680c5b244d2101537ee"),
  redirect(fs.readFileSync(path.join(upstream,file), "utf8"), "fixedRedirect", "version",
    "5e5c4a977437411c999d2b320eb33f6d98c965a1d115ddad3b31366093e6aef9"),
  "function evictHead(retained: number, cap: number, count: number): boolean { return " + evict + "; }",
  "function shiftedOffset(base: number, size: number, tail: number): number { return base + (size - tail); }",
  "function lostBytes(from: number, earliest: number): boolean { return " +
    lossy.initializer.getText().replace("this.earliest", "earliest") + "; }",
  ""
];
fs.writeFileSync(path.join(output, "Observations.ts"), src.join("\n"));
