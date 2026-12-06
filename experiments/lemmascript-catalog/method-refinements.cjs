// Derive each obligation from the input signature, independently of both Lean outputs.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, work, ...inputs] = process.argv.slice(2);
const {ts, parse} = require("./source.cjs")(compiler);

function leanType(type) {
  if (type && ts.isArrayTypeNode(type)) return "(Array " + leanType(type.elementType) + ")";
  switch (type?.kind) {
    case ts.SyntaxKind.BooleanKeyword: return "Bool";
    case ts.SyntaxKind.StringKeyword: return "String";
    case ts.SyntaxKind.NumberKeyword: return "Int";
    default: throw Error("Unsupported projected type: " + type?.getText());
  }
}

const files = inputs.map(input => path.basename(input)).sort();
const imports = [], proofs = [];
for (const file of files) {
  const program = path.basename(file, ".ts");
  if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(program)) throw Error("Invalid module name: " + program);
  imports.push("import «" + program + ".def»");
  const tree = parse(fs.readFileSync(path.join(work, file), "utf8"));
  if (tree.parseDiagnostics.length || !tree.statements.length) throw Error("Invalid or empty projection: " + file);
  for (const fun of tree.statements) {
    if (!ts.isFunctionDeclaration(fun) || !fun.name || !fun.body || fun.typeParameters ||
        fun.modifiers?.length || fun.asteriskToken) throw Error("Unexpected projected declaration in " + file);
    const name = fun.name.text;
    const binders = [], args = [];
    for (const param of fun.parameters) {
      if (!ts.isIdentifier(param.name) || param.dotDotDotToken || param.questionToken || param.initializer) {
        throw Error("Unsupported parameter in " + file + ": " + param.getText());
      }
      const arg = "x" + args.length;
      args.push(arg);
      binders.push("(" + arg + " : " + leanType(param.type) + ")");
    }
    const applied = ["«" + name + "»", ...args].join(" ");
    proofs.push(["theorem «" + name + "»", ...binders, ":"].join(" ") + "\n" +
      "    (_root_." + applied + " : Option " + leanType(fun.type) + ") = some (_root_.Pure." + applied + ") := rfl");
  }
}
if (!proofs.length) throw Error("No projected methods found");
fs.writeFileSync(path.join(work, "MethodRefinements.lean"),
  imports.join("\n") + "\n\nnamespace HarnessSecurity.MethodRefinements\n\n" +
  proofs.join("\n\n") + "\n\nend HarnessSecurity.MethodRefinements\n");
console.log(proofs.length + " method equality obligations from " + files.length + " TypeScript inputs");
