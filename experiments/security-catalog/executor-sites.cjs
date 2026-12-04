// Inventory direct, named boundary operations in the fixed apps/packages src
// trees. This syntactic check does not resolve arbitrary JS aliasing or plugins.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
module.exports=function sites(ts,root) {
  const expected={
    install:["packages/core/tool-executor-native/src/index.ts","packages/core/tool-executor-ptc/src/index.ts"],
    makePipeline:["packages/core/tool-executor-native/src/index.ts","packages/core/tool-executor-ptc/src/index.ts","packages/core/tool-executor-ptc/src/run-code.ts"],
    batch:["packages/core/tool-executor-native/src/index.ts","packages/core/tool-executor-ptc/src/index.ts"],
    dispatch:["packages/core/tool-executor-ptc/src/ptc.ts","packages/core/tools/src/batch.ts"],
    body:["packages/core/tools/src/pipeline.ts"],
    public:["packages/core/agent-loop/src/agent.ts","packages/experimental/cua-mcp/src/server.ts"],
  };
  const hits=Object.fromEntries(Object.keys(expected).map(k=>[k,[]]));
  function inspect(file) {
    const code=fs.readFileSync(path.join(root,file),"utf8");
    if(!/setExecutor|ToolExecutionPipeline|executeToolBatch|dispatchToolBody|\bexecute\b|\bdispatch\b/.test(code))return;
    const tree=ts.createSourceFile(file,code,ts.ScriptTarget.Latest,true);
    function visit(n) {
      // Ignore type annotations and string-valued API documentation.
      const expr=n.expression;
      const key=x=>ts.isPropertyAccessExpression(x)?x.name.text:ts.isIdentifier(x)?x.text:
        ts.isElementAccessExpression(x)&&ts.isStringLiteral(x.argumentExpression)?x.argumentExpression.text:"";
      const add=op=>hits[op].push(file);
      if(ts.isNewExpression(n)&&key(expr)==="ToolExecutionPipeline")add("makePipeline");
      if(ts.isCallExpression(n)){
        const method=key(expr), receiver=expr.expression && key(expr.expression);
        if(method==="setExecutor")add("install");
        if(method==="executeToolBatch")add("batch");
        if(method==="dispatch" && ["pipeline","executor"].includes(receiver))add("dispatch");
        if(method==="dispatchToolBody")add("body");
        if(method==="execute" && receiver==="tools")add("public");
      }
      ts.forEachChild(n,visit);
    }
    visit(tree);
  }
  function walk(dir) {
    for(const e of fs.readdirSync(path.join(root,dir),{withFileTypes:true})){
      const f=dir+"/"+e.name;
      if(e.isDirectory()){
        if(!["node_modules",".git","dist","build"].includes(e.name) && f!=="packages/test-support")walk(f);
      }else if(e.isFile() && f.includes("/src/") && /\.[cm]?[jt]sx?$/.test(e.name))inspect(f);
    }
  }
  walk("apps");walk("packages");
  for(const [kind,files] of Object.entries(expected))assert.deepEqual(hits[kind].sort(),files,kind);
  return Object.values(hits).flat().length;
};
