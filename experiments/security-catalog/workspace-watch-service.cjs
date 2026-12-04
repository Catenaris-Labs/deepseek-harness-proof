// Preserve the registered lookup closure, stream method and standard decorator initializers.
module.exports = function watchService(compiler, root, runtime) {
  const {ts, only, decl} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler, root);
  const tree = file("api/workspace-files/src/index.ts");
  const klass = only(tree, n => ts.isClassDeclaration(n) && n.name?.text === "WorkspaceFiles");
  const ctor = only(klass, ts.isConstructorDeclaration);
  const code = decl(tree, "workspaceFileScopeOf").getText() + "\nclass Service extends Base {\n" +
    ctor.getText() + "\n" + decl(klass, "changes").getText() + "\n}";
  const js = ts.transpileModule(code, {compilerOptions: {target:ts.ScriptTarget.ES2022,
    module:ts.ModuleKind.CommonJS, experimentalDecorators:false}}).outputText;
  const Feed = require("./workspace-feed-fixture.cjs")(compiler, root, runtime.RemoteError);
  class Base {
    constructor(_ctx, key) { this.typertRemote = {service:this, serviceKey:key, namespace:key}; }
  }
  return Function("Base","WorkspaceChangeFeed","Remote",js+"\nreturn Service")(Base,Feed,runtime.Remote);
};
