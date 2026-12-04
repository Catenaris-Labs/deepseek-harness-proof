// Preserve the registered lookup closure, stream method and standard decorator initializers.
module.exports = function watchService(compiler, root, runtime, binary = false) {
  const {ts, only, decl} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler, root);
  const tree = file("api/workspace-files/src/index.ts");
  const klass = only(tree, n => ts.isClassDeclaration(n) && n.name?.text === "WorkspaceFiles");
  const ctor = only(klass, ts.isConstructorDeclaration);
  const names = binary ? ["readBytes","inspect","locateFile","relativePath","statOf","resolveWindow"] : ["changes"];
  const numeric = binary ? decl(tree,"integerAtLeast").getText() : "";
  const code = numeric + "\n" + decl(tree, "workspaceFileScopeOf").getText() + "\nclass Service extends Base {\n" +
    ctor.getText() + "\n" + names.map(name => decl(klass, name).getText()).join("\n") + "\n}";
  const js = ts.transpileModule(code, {compilerOptions: {target:ts.ScriptTarget.ES2022,
    module:ts.ModuleKind.CommonJS, experimentalDecorators:false}}).outputText;
  const Feed = require("./workspace-feed-fixture.cjs")(compiler, root, runtime.RemoteError);
  class Base {
    constructor(ctx, key) { this.ctx = ctx; this.typertRemote = {service:this, serviceKey:key, namespace:key}; }
  }
  const {posix,win32} = require("node:path");
  return Function("Base","WorkspaceChangeFeed","Remote","RemoteError","NUL","posix","win32",js+"\nreturn Service")(
    Base,Feed,runtime.Remote,runtime.RemoteError,"\0",posix,win32);
};
