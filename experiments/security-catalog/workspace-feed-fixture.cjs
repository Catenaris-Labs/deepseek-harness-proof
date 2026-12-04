// Use the upstream deque and both original feed classes, including cleanup.
module.exports = function workspaceFeed(compiler,root,RemoteError){
  const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,root);
  const klass=(tree,name)=>only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text===name).getText();
  const deque=file("util/deque/src/index.ts");
  const Deque=load(declarations(deque,["MIN_CAPACITY"])+"\n"+klass(deque,"Deque"),"Deque");
  const tree=file("api/workspace-files/src/changes.ts");
  return load(klass(tree,"ChangeFollower")+"\n"+klass(tree,"WorkspaceChangeFeed"),"WorkspaceChangeFeed",{Deque,RemoteError});
};
