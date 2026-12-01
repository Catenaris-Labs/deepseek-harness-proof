// Lower the stat check, per-chunk counter and ordered Buffer.concat from the
// local provider. Node supplies the chunk sequence and its byte lengths.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, upstream, output] = process.argv.slice(2);
const {ts, parse, only, decl, pinned} = require("./source.cjs")(compiler);
function method(file, name, hash) {
  return pinned(decl(parse(fs.readFileSync(path.join(upstream, "packages", file), "utf8")), name), hash);
}
method("fs/fs-local/src/index.ts", "readBytes", "2d503cc24078a17c645ad09a3d95d2b3bd60c08c4b06c4d397901ea291219265");
const body = method("fs/fs-local/src/fsio.ts", "readWholeBytes",
  "6de54bc9b392779639b8c25c583113b002662b61bb0cd86fb295ceae8a56627e");
const early = only(body, n => ts.isIfStatement(n) && n.expression.getText().includes("info.size"));
const loop = only(body, ts.isForOfStatement);
const [increment, guard, append] = loop.statement.statements;
if (!loop.awaitModifier || increment.expression.getText() !== "bytes += chunk.length" ||
    append.expression.getText() !== "chunks.push(chunk)" ||
    only(body, ts.isReturnStatement).expression.getText() !== "Buffer.concat(chunks, bytes)")
  throw Error("unrecognized chunk accumulation");
const code = [
  "function statTooLarge(size: number, maxBytes: number): boolean { return " +
    early.expression.getText().replace("info.size", "size") + "; }",
  "function addChunk(bytes: number, length: number): number { return bytes + length; }",
  "function streamTooLarge(bytes: number, maxBytes: number): boolean { return " + guard.expression.getText() + "; }",
  ""
];
fs.writeFileSync(path.join(output,"DownloadProgram.ts"), code.join("\n"));
