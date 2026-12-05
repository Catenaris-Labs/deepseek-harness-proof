// Execute resource selection, preloading and the module-cache implementation.
// The filesystem and jiti.import return fixture data and inert factory objects.
const assert = require("node:assert/strict");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {ts, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler, root);
const {literal,oracle} = require("./oracle.cjs");
const core = name => file("coding-agent/src/core/"+name+".ts");
const pkg = core("package-manager"), resources = core("resource-loader"), modules = core("extensions/loader");
const info = core("source-info"), pathTree = file("coding-agent/src/utils/paths.ts");
const functions = (tree,names,env={}) => load(declarations(tree,names),"{"+names.join(",")+"}",env);
const cwd="/work", agentDir="/user/agent", bools=[false,true];
const alias="/user/alias.ts", target="/user/a.ts";
const paths = functions(pathTree,["UNICODE_SPACES","normalizeWindowsShellPath","normalizePath","resolvePath",
  "getPlatformPathApi","getPathComparisonKey","pathsEqual","canonicalizePath","isLocalPath"],{
  posix:path.posix,win32:path.win32,isAbsolute:path.isAbsolute,join:path.join,nodeResolvePath:path.resolve,
  homedir:()=>"/user",fileURLToPath:require("node:url").fileURLToPath,
  realpathSync:p=>p===alias?target:p
});
const sourceInfo=functions(info,["BUILTIN_PATH_PREFIX","isSyntheticPath","getSyntheticPathSource","getResourcePathKey",
  "createSyntheticSourceInfo"],paths);
const env={...paths,...sourceInfo,path,join:path.join,dirname:path.dirname,CONFIG_DIR_NAME:".pi",getHomeDir:()=>"/user"};
const list=xs=>"["+xs.join(", ")+"]";
const strings=xs=>list(xs.map(literal));
const option=x=>x===undefined?"none":"(some "+literal(x)+")";
const defs=["open HarnessSecurity.PiExtensions"];
const checks=oracle(out,"PiExtensionObservations","PiExtensions",defs);
const key=sourceInfo.getResourcePathKey;
const merge=p=>sourceInfo.isSyntheticPath(p)?p:paths.resolvePath(p,cwd,{trim:true});
const loadPath=p=>paths.resolvePath(p,cwd,{normalizeUnicodeSpaces:true});
const loadKey=p=>key(sourceInfo.isSyntheticPath(p)?p:loadPath(p));
const filenames=[alias,target,"/work/sub/file.ts","./sub/file.ts","  ./sub/file.ts  ","/work/new.ts",
  "/work/missing.ts","/user/b.ts","/work/a\u2009b.ts","builtin:mcp","builtin:other",""];
const domain=new Set(filenames);
for(const f of [merge,key,loadPath,loadKey,paths.canonicalizePath]) for(const s of [...domain]) domain.add(f(s));
function op(name,f) {
  const changed=[...domain].filter(s=>f(s)!==s);
  defs.push("def "+name+" (s : String) : String := "+
    changed.map(s=>"if s = "+literal(s)+" then "+literal(f(s))+" else ").join("")+"s");
}
op("mergePath",merge); op("resourceKey",key); op("loadPath",loadPath); op("loadKey",loadKey); op("canonical",paths.canonicalizePath);
defs.push("def fixturePaths : Paths := ⟨mergePath, resourceKey, loadPath, loadKey, canonical⟩");
function entry(p,scope="user",source="auto",enabled=true,origin="top-level") {
  return {path:p,scope,source,enabled,origin};
}
const rowsTerm=rows=>list(rows.map(r=>"⟨"+[r.path,r.source,r.scope,r.origin,r.enabled].map(literal).join(", ")+"⟩"));
function loaderRuntime(state) {
  const native=declarations(modules,["useExtensionCacheCwd","clearExtensionCache","isCurrentCacheToken",
    "loadExtensionModule","createExtension","initializeExtension","loadExtension","loadExtensionsInternal",
    "loadExtensionsCached","loadExtensionFromFactory"]).replace("import.meta.url",JSON.stringify("fixture://loader"));
  return load("const extensionCache=new Map(); let extensionCacheCwd, extensionCacheGeneration=0;\n"+native,
    "{loadExtensionsCached,loadExtensionFromFactory,loadExtensionModule,useExtensionCacheCwd,clearExtensionCache,extensionCache}",{
    ...env,time:()=>{},usesEmbeddedModules:false,isTypeScriptSourceRuntime:false,getAliases:()=>({}),
    createEventBus:()=>({}),createExtensionRuntime:()=>({}),
    createExtensionAPI:e=>({api:{path:e.path},commit:()=>{},discard:()=>{}}),
    getCreateJiti:async()=>()=>({import:async p=>state.onImport(p)})
  });
}
const owner=only(pkg,n=>ts.isClassDeclaration(n)&&n.name?.text==="DefaultPackageManager");
const settingsTree=core("settings-manager");
const settingsClass=only(settingsTree,n=>ts.isClassDeclaration(n)&&n.name?.text==="SettingsManager");
const textFns=functions(file("coding-agent/src/utils/text.ts"),["splitBom","stripBom"]);
const SettingsManager=load(declarations(settingsTree,["isMergeableObject","deepMergeObjects","mergeDefaultTools","deepMergeSettings"])+
  "\n"+settingsClass.getText(),"SettingsManager",{...paths,...textFns});
const pkgHelpers=functions(pkg,["RESOURCE_TYPES","resourcePrecedenceRank","getOverridePatterns","isEnabledByOverrides",
  "applyAutoloadDisabledPatterns","isPattern","splitPatterns","applyPatterns"],env);
const trust=core("project-trust");
const trustChoices=functions(core("trust-manager"),["normalizeCwd","getProjectTrustParentPath","getProjectTrustOptions"],env);
const decideTrust=load(declarations(trust,["resolveProjectTrusted","selectProjectTrustOption","formatProjectTrustPrompt",
  "saveProjectTrustPromptResult"]),"resolveProjectTrusted",{...env,...trustChoices,APP_NAME:"Pi",
    SETTINGS_DEFAULTS:{defaultProjectTrust:"ask"},hasTrustRequiringProjectResources:()=>true,
    emitProjectTrustEvent:async()=>({errors:[]})});
const warningHelpers=functions(resources,["collectExtensionPackageWarnings","collectPackageInstallWarnings",
  "mergeExtensionWarnings","omitReplacedExtensions"],env);
const stop=Symbol("final extensions collected");
async function exercise(project,user,hasPre,decision,disabled,genericRows,configured=false,external) {
  const cwd=external?.cwd??"/work";
  const packageFile="/work/package.ts",localFile="/work/local.ts";
  const projectConfig=configured?{packages:[packageFile],extensions:[localFile]}:{};
  const phases=[],registerCalls=[],iterations=[];
  const state={onImport:p=>{
    phases.at(-1).imports.push(p);
    return p.endsWith("missing.ts")?undefined:()=>{};
  }};
  const runtime=loaderRuntime(state);
  const settings=SettingsManager.fromStorage({
    withLock:(scope,read)=>read(JSON.stringify(scope==="project"?projectConfig:{}))
  },{projectTrusted:!hasPre&&decision});
  const Manager=methods(owner,["resolve","resolveExtensionSources","dedupePackages","resolvePackageSources","resolveLocalEntries",
    "getTargetMap","addResource","createAccumulator","toResolvedPaths","addAutoDiscoveredResources",
    "parseSource","getPackageIdentity","getPackageSourceString","getBaseDirForScope","resolvePathFromBase",
    "assertProjectTrustedForScope","findAutoloadDeltaBase","resolveLocalExtensionSource","collectFilesFromPaths"],{
      ...env,...pkgHelpers,existsSync:p=>p===packageFile||p===localFile,statSync:()=>({isFile:()=>true}),
      collectAncestorAgentsSkillDirs:()=>[],collectAutoSkillEntries:()=>[],
      collectAutoPromptEntries:()=>[],collectAutoThemeEntries:()=>[],collectAutoExtensionEntries:dir=>
        (dir===cwd+"/.pi/extensions"?project:user).map(r=>r.path)
    });
  const manager=Object.assign(new Manager(),{cwd,agentDir,settingsManager:settings,builtinExtensions:["mcp"]});
  if(genericRows) {
    manager.resolve=async()=>{
      const acc=manager.createAccumulator();
      for (const r of genericRows) manager.addResource(acc.extensions,r.path,r,r.enabled);
      return manager.toResolvedPaths(acc);
    };
  }
  const names=["reload","loadCurrentExtensionSet","loadFinalExtensionSet","loadProjectTrustExtensions","loadExtensionPaths",
    "resolveExtensionLoadPath","getExtensionPathKey","mergePaths","resolveResourcePath","loadExtensionFactories"];
  const Loader=methods(resources,names,{...env,...warningHelpers,resetTimings:()=>{},
    loadExtensionFromFactory:async(...args)=>{registerCalls.push({path:args[4],factory:args[0].tag});return runtime.loadExtensionFromFactory(...args);},
    loadExtensionsCached:async(files,...args)=>{
      const round={files:[...files],imports:[],trusted:settings.isProjectTrusted()};
      phases.push(round);
      const result=await runtime.loadExtensionsCached(files,...args);
      round.ok=result.extensions.map(e=>key(e.resolvedPath));
      round.failed=result.errors.map(e=>loadKey(e.path));
      return result;
    }});
  const loader=Object.assign(new Loader(),{cwd,agentDir,packageManager:manager,settingsManager:settings,
    builtinExtensions:new Map([["mcp",{factory:Object.assign(()=>{},{tag:"mcp factory"})}]]),disabledBuiltinExtensions:new Set(disabled),
    additionalExtensionPaths:[],extensionFactories:[],addExtensionConflictDiagnostics:()=>{},
    applyExtensionSourceInfo:()=>{throw stop;}
  });
  const final=loader.loadFinalExtensionSet.bind(loader);
  loader.loadFinalExtensionSet=(selected,pre)=>{iterations.push(selected);return final(selected,pre);};
  const hasSaved=disabled.length>0;
  const resolveProjectTrust=({extensionsResult})=>decideTrust({cwd,extensionsResult,trustStore:{get:()=>hasSaved?decision:null},
    projectTrustContext:{hasUI:true,ui:{select:async()=>decision?"Trust (this session only)":"Do not trust (this session only)"}}});
  await assert.rejects(loader.reload(hasPre?{resolveProjectTrust:external?.resolve??resolveProjectTrust}:undefined),e=>e===stop);
  if(external)return phases.map(round=>round.imports);
  const trustPhases="PiTrust.phases "+option(hasPre?undefined:decision)+" "+option(hasSaved?decision:undefined)+
    " true true true true "+decision;
  checks.observe("("+trustPhases+").toArray",phases.map(round=>round.trusted));
  assert.equal(phases.length,hasPre?2:1);
  const builtins=[entry("builtin:mcp","user","builtin")];
  let cached="([] : List String)";
  for(const [i,round] of phases.entries()){
    const pre=hasPre&&i===0;
    const pkgRows=configured?[entry(packageFile,"project",packageFile,true,"package")]:[];
    const localRows=configured?[entry(localFile,"project","local")]:[];
    const cfg="⟨"+[pkgRows,localRows,project,builtins].map(rowsTerm).join(", ")+"⟩";
    const rows=genericRows?rowsTerm(genericRows):"(inputs "+round.trusted+" "+cfg+" "+rowsTerm(user)+" "+rowsTerm(builtins)+")";
    const selected="selection fixturePaths "+pre+" "+strings(disabled)+" "+rows;
    checks.observe("("+selected+").toArray",pre?round.files:iterations[0]);
    const prior=hasPre&&!pre?phases[0]:{ok:[],failed:[]};
    const files="fileAttempts fixturePaths "+pre+" "+strings(disabled)+" "+strings(prior.ok)+" "+strings(prior.failed)+" "+rows;
    checks.observe("("+files+").toArray",round.files.map(loadPath));
    const valid='(fun s => !(s.endsWith "missing.ts"))';
    const cacheRun="runImports canonical "+valid+" "+cached+" ("+files+")";
    checks.observe("("+cacheRun+").1.toArray",round.imports);
    cached="("+cacheRun+").2";
    if(!pre){
      const toLoad="remaining fixturePaths "+strings(prior.ok)+" "+strings(prior.failed)+" ("+selected+")";
      const registry='(fun s => if s = "mcp" then some "mcp factory" else none)';
      const calls="builtinCalls "+registry+" ("+toLoad+")";
      checks.observe("(("+calls+').map (fun x => x.1 ++ " " ++ x.2)).toArray',
        registerCalls.map(c=>c.path+" "+c.factory));
    }
  }
  assert.deepEqual(registerCalls.map(c=>c.path),iterations[0].filter(p=>p==="builtin:mcp"));
}
async function cacheObservations() {
  const p=alias, canonical=target;
  for(const initial of ["empty","same","other","stale"]) for(const hit of bools) for(const expire of bools)
    for(const imported of [undefined,"fresh"]) {
      const factory=tag=>Object.assign(()=>{},{tag});
      let runtime, calls=[];
      runtime=loaderRuntime({onImport:s=>{
        calls.push(s);
        if(expire)runtime.clearExtensionCache();
        return imported&&factory(imported);
      }});
      const original=runtime.useExtensionCacheCwd(cwd);
      if(initial==="other")runtime.useExtensionCacheCwd("/different");
      if(initial==="stale"){runtime.clearExtensionCache();runtime.useExtensionCacheCwd(cwd);}
      runtime.extensionCache.set("/unrelated.ts",factory("unrelated"));
      if(hit)runtime.extensionCache.set(p,factory("old"));
      // Capture only writes performed by this call.
      const writes=[],put=runtime.extensionCache.set.bind(runtime.extensionCache);
      runtime.extensionCache.set=(k,v)=>{writes.push(k+":"+v.tag);return put(k,v);};
      const observed=await runtime.loadExtensionModule(p,initial==="empty"?undefined:original);
      const live="(piCurrentExtensionToken "+[initial!=="empty",initial!=="other",initial!=="stale"&&initial!=="other"].join(" ")+")";
      const after=expire?"false":live;
      const lookup="(fun s => if s = "+literal(p)+" then "+option(hit?"old":undefined)+" else none)";
      const term="moduleResult canonical "+literal(p)+" "+live+" "+after+" "+lookup+" "+option(imported);
      checks.observe("("+term+" : ModuleResult String).imported.toList.toArray",calls);
      checks.observe("("+term+" : ModuleResult String).factory.toList.toArray",observed?[observed.tag]:[]);
      checks.observe("(("+term+" : ModuleResult String).write.toList.map (fun x => x.1 ++ \":\" ++ x.2)).toArray",writes);
      assert.ok(calls.every(s=>s===canonical));
    }
}
async function run() {
  const project=[entry(alias,"project"),entry("/work/new.ts","project"),entry("/work/a\u2009b.ts","project")];
  const user=[entry(target),entry("/user/b.ts"),entry("/work/missing.ts")];
  for(const pre of bools) for(const decision of bools) for(const disabled of [[],["mcp"]]){
    await exercise(project,user,pre,decision,disabled);
    await exercise([],[],pre,decision,disabled);
    await exercise(project,user,pre,decision,disabled,undefined,true);
  }
  const mixed=[entry(target,"user","local"),entry(alias,"project","auto",false),
    entry(target,"project","local"),entry("./sub/file.ts","user","pkg",true,"package"),
    entry("  ./sub/file.ts  ","user"),entry(""),entry("builtin:mcp","user","builtin"),entry("builtin:other","user","builtin"),
    entry("/work/a\u2009b.ts"),entry("/work/a b.ts")];
  for(const rows of [mixed,[...mixed].reverse(),mixed.slice(2)]) for(const pre of bools)
    await exercise([],[],pre,true,[],rows);
  await cacheObservations();
  console.log("Pi extension observations:",checks.write());
}
module.exports.observeProjectStartup=(cwd,resolve,initialDecision=false)=>exercise([entry(path.join(cwd,"fixture-extension.ts"),"project")],
  [],resolve!==undefined,initialDecision,[],undefined,false,{cwd,resolve});
if(require.main===module)run().catch(e=>{console.error(e);process.exitCode=1;});
