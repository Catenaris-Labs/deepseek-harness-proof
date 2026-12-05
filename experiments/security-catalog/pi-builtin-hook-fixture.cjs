// Run all stock factory bodies against the pinned loader API. Non-registration
// dependencies (renderer, schema contents, provider transports) are inert.
const assert = require("node:assert/strict");
module.exports = function builtinFixture(compiler,root) {
  const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file, load, methods, declarations} = require("./source-fixture.cjs")(compiler,root);
  const core = n => file("coding-agent/src/core/"+n+".ts");
  const ext = n => file("coding-agent/src/extensions/"+n+".ts");
  const get = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
  const loader = core("extensions/loader");
  const info = get(core("source-info"), ["BUILTIN_PATH_PREFIX","getSyntheticPathSource","isSyntheticPath","getResourcePathKey","createSyntheticSourceInfo"]);
  const {createExtensionRuntime, loadExtensionFromFactory} = get(loader, ["createExtensionRuntime","createExtension",
    "createExtensionAPI","initializeExtension","loadExtensionFromFactory"], {
    ...info, ...get(core("mcp-servers"),["McpServerRegistry"]), resolvePath:p=>p, time:()=>{}
  });
  function fromEntry(name,names,env) {
    const tree=ext(name+"/index");
    const assign=tree.statements.find(ts.isExportAssignment);
    return load(declarations(tree,names),assign ? assign.expression.getText() : names[0],env);
  }
  const {createCodemodeToolDefinition}=get(ext("codemode/tool"),["createCodemodeToolDefinition"],{
    CODEMODE_TOOL_NAME:"codemode",createCodemodeDescription:()=>"",codemodeToolSystemPromptContribution:{snippet:"",guidelines:[]},
    codemodeSchema:{},CODEMODE_SOURCE_GRAMMAR:"",codemodeRenderers:{}
  });
  const {createToolSearchToolDefinition}=get(ext("tool-search/tool"),["createToolSearchToolDefinition"],{
    TOOL_SEARCH_TOOL_NAME:"tool_search",TOOL_SEARCH_DESCRIPTION:"",toolSearchSchema:{}
  });
  const {createLlamaProvider}=get(ext("llama/provider"),["createLlamaProvider"],{
    LLAMA_PROVIDER_ID:"llama.cpp",llamaCppClassifyApi:()=>({}),typesafeSystemOneApi:()=>({}),
    DEFAULT_LLAMA_SERVER_URL:"http://localhost",llamaInferenceUrl:url=>url
  });
  const builtins=get(ext("index"),["builtInExtensions"],{
    llamaExtension:fromEntry("llama",["llamaExtension"],{createLlamaProvider}),
    codemodeExtension:fromEntry("codemode",["createCodemodeExtension","readMode","readInlineBudget"],{createCodemodeToolDefinition}),
    toolSearchExtension:fromEntry("tool-search",["createToolSearchExtension"],{createToolSearchToolDefinition}),
    mcpExtension:fromEntry("mcp",["createMcpExtension","DEFAULT_STARTUP_WAIT_MS"],{openBrowser:()=>{throw Error("unused")}})
  }).builtInExtensions;
  const resources=core("resource-loader");
  const pkg=core("package-manager");
  const pkgOwner=only(pkg,n=>ts.isClassDeclaration(n)&&n.name?.text==="DefaultPackageManager");
  const loop=only(pkgOwner,n=>ts.isForOfStatement(n)&&n.expression.getText()==="this.builtinExtensions");
  const packageMethods=methods(pkgOwner,["addResource","createAccumulator","toResolvedPaths"],
    {...info,...get(pkg,["resourcePrecedenceRank"])});
  const builtinResources=load("function resources() { const accumulator=this.createAccumulator();"+
    "const globalSettings={},projectSettings={},globalBaseDir='/user',projectBaseDir='/work';"+
    loop.getText()+"; return this.toResolvedPaths(accumulator).extensions; }","resources",
    {...info,...get(pkg,["getOverridePatterns","isEnabledByOverrides","applyAutoloadDisabledPatterns"])});
  const Manager=methods(resources,["loadExtensionPaths","loadFinalExtensionSet","getExtensionPathKey",
    "resolveExtensionLoadPath","loadExtensionFactories","addExtensionConflictDiagnostics","detectExtensionConflicts",
    "resolveResourcePath","mergePaths"],{
    ...info,...get(resources,["omitReplacedExtensions","mergeExtensionWarnings"],info),loadExtensionFromFactory,
    loadExtensionsCached:async files=>{
      assert.deepEqual(files,[]);
      return {extensions:[],errors:[],warnings:[],runtime:createExtensionRuntime()};
    }
  });
  const Runner=methods(core("extensions/runner"),["hasHandlers"]);
  const sdk=core("sdk");
  async function initialize(paths,failedNames,fresh=false) {
    const manager=new Manager();
    Object.assign(manager,{cwd:"/work",eventBus:{},extensionFactories:[],builtinExtensions:new Map(builtins.map(b=>[b.name,{
      ...b, factory:async api=>{await b.factory(api); if (failedNames.includes(b.name)) throw Error("factory fixture");}
    }]))});
    let rows;
    if (fresh) {
      const pm=Object.assign(new packageMethods(),{builtinExtensions:[...manager.builtinExtensions.keys()]});
      rows=builtinResources.call(pm);
      paths=manager.mergePaths([],rows.filter(r=>r.enabled).map(r=>r.path));
    }
    const loaded=await manager.loadFinalExtensionSet(paths,undefined);
    const failed=failedNames.map(n=>"builtin:"+n);
    const known=builtins.map(b=>"builtin:"+b.name);
    const expected=paths.filter(p=>known.includes(p)&&!failed.includes(p));
    assert.deepEqual(loaded.extensions.map(e=>e.path),expected,JSON.stringify(loaded.errors));
    assert.deepEqual(loaded.errors.map(e=>e.path),paths.filter(p=>!expected.includes(p)));
    const runner=Object.assign(new Runner(),{extensions:loaded.extensions});
    return {rows,paths,runner,failed,loaded};
  }
  return {initialize,names:builtins.map(b=>b.name), transform:runner=>get(sdk,["transformProviderPayload"],{extensionRunnerRef:{current:runner}}).transformProviderPayload};
};
