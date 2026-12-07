// Compare argument selection and native call operands against the pinned TS
// bodies. Node's filesystem is observed at call entry without touching files.
const fs = require("node:fs");
const path = require("node:path");
const {literal} = require("./oracle.cjs");
const [compiler,dsh,pi,out] = process.argv.slice(2);
const {decl,parse} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const write = file("fs/tool-fs/src/write.ts");
class ToolArgsError extends Error {}
const decode = load(declarations(write,["parseWriteArgs"]),"parseWriteArgs",{ToolArgsError});
const lines = ["import WriteInputSource","import PiWriteNativeSource","open HarnessSecurity"];
for (const [raw,content] of [["","x"],["   ","x"],[" ","x"],[" α.txt ","正文🙂"],["notes",""]]) {
  let expected;
  try {
    const input = decode({file_path:raw,content});
    expected = "some ("+literal(input.filePath)+","+literal(input.content)+")";
  } catch (e) {
    if (!(e instanceof ToolArgsError)) throw e;
    expected = "none";
  }
  lines.push("#guard ((WriteInputSource.parse (fun _ => "+literal(raw.trim())+") "+
    "{file_path := "+literal(raw)+", content := "+literal(content)+"}).map (fun x => (x.path,x.content))) == "+expected);
}
const tree = parse(fs.readFileSync(path.join(pi,"packages/coding-agent/src/core/tools/write.ts"),"utf8"));
const nodeCalls = [];
const local = load("const defaultWriteOperations = "+decl(tree,"defaultWriteOperations").initializer.getText(),
  "defaultWriteOperations",{
    fsMkdir: async (dir,options) => nodeCalls.push(["mkdir",dir,options.recursive]),
    fsWriteFile: async (dest,body,enc) => nodeCalls.push(["writeFile",dest,body,enc]),
  });
async function main() {
  await local.mkdir("/one/二");
  await local.writeFile("/one/二/notes","正文🙂");
  const [directory,write] = nodeCalls;
  const request = args => "."+args[0]+" "+args.slice(1).map(literal).join(" ");
  lines.push('#guard PiWriteNativeSource.delegate (.mkdir "/one/二") == '+request(directory));
  lines.push('#guard PiWriteNativeSource.delegate (.write "/one/二/notes" "正文🙂" "ignored") == '+request(write));
  fs.writeFileSync(path.join(out,"P1WriteInputObservations.lean"),lines.join("\n")+"\n");
}
main().catch(error => {console.error(error);process.exitCode = 1;});
