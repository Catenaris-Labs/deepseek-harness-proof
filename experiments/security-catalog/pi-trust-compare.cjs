// Run pinned Pi methods with in-memory settings and inert discovery endpoints.
// Record accesses before returning any file content or executing an extension.
const assert = require("node:assert/strict");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, load, methods, declarations} = require("./source-fixture.cjs")(compiler, root);
const {literal, expr, oracle} = require("./oracle.cjs");
const checks = oracle(out, "PiTrustObservations", "PiTrust");
const core = name => file("coding-agent/src/core/"+name+".ts");
const main = file("coding-agent/src/main.ts");
const settings = core("settings-manager");
const project = core("project-trust");
const resource = core("resource-loader");
const cwd = "/project";
const agentDir = "/user/agent";
const CONFIG_DIR_NAME = ".pi";
const classNode = only(settings, n => ts.isClassDeclaration(n) && n.name?.text === "SettingsManager");
const paths = file("coding-agent/src/utils/paths.ts");
const text = file("coding-agent/src/utils/text.ts");
const normalizePath = load(declarations(paths,["normalizePath","normalizeWindowsShellPath"]), "normalizePath", {
  homedir: () => "/user", join: path.join, fileURLToPath: require("node:url").fileURLToPath
});
const stripBom = load(declarations(text,["splitBom","stripBom"]),"stripBom");
const defaultPolicy = only(core("settings-defaults"), n => ts.isPropertyAssignment(n) && n.name.text==="defaultProjectTrust");
const SETTINGS_DEFAULTS = {defaultProjectTrust:defaultPolicy.initializer.text};
const SettingsManager = load(declarations(settings,["isMergeableObject","deepMergeObjects","mergeDefaultTools","deepMergeSettings"])+
  "\n"+classNode.getText(), "SettingsManager", {normalizePath, stripBom, SETTINGS_DEFAULTS});
const option = x => x === undefined ? "none" : "(some "+literal(x)+")";
const view = (dir,policy) => "(⟨"+option(dir)+", "+literal(policy??"")+"⟩ : PiTrust.SettingsView)";
const stockDir = load("function choose(parsed, envSessionDir, startupSettingsManager) {return "+
  decl(main,"sessionDir").initializer.getText()+";}","choose");
const runtime = decl(main,"createRuntime");
const initial = load("function enter(parsed, projectTrustByCwd, hasTrustRequiringProjectResources, trustStore, cwd) {"+
  ["cachedProjectTrust","hasTrustRequiringResources","shouldResolveProjectTrust","projectTrusted"].map(name=>
    "const "+decl(runtime,name).getText()+";").join("\n")+"return {projectTrusted,shouldResolveProjectTrust};}","enter");
const inertEntries = dir => [dir];
function projectKinds(manager) {
  const recorded = [];
  const Discovery = methods(corePackage,["addAutoDiscoveredResources"],{
    join:path.join, dirname:path.dirname, getHomeDir:()=>"/user", pathsEqual:(a,b)=>a===b,
    collectAncestorAgentsSkillDirs:()=>["/user/.agents/skills"],
    collectAutoExtensionEntries:inertEntries, collectAutoSkillEntries:inertEntries,
    collectAutoPromptEntries:inertEntries, collectAutoThemeEntries:inertEntries,
    isEnabledByOverrides:()=>true
  });
  const discovery = Object.assign(new Discovery(),{settingsManager:manager,cwd,
    getTargetMap:(_,kind)=>kind,addResource:(kind,entry,meta)=>{
      if (meta.scope==="project") recorded.push(kind);
    }});
  discovery.addAutoDiscoveredResources({},manager.getGlobalSettings(),manager.getProjectSettings(),agentDir,cwd+"/.pi");
  return recorded;
}
const corePackage = core("package-manager");
const stop = Symbol("observed final package resolution");
const Loader = methods(resource,["loadProjectTrustExtensions","reload"],{resetTimings:()=>{}});
const Prompt = (trusted, present, globalPresent) => {
  const probes=[];
  const Actual = methods(resource,["discoverSystemPromptFile","discoverAppendSystemPromptFile"],{
    join:path.join,CONFIG_DIR_NAME,existsSync:p=>{probes.push(p);return p.startsWith(cwd+"/") ? present : globalPresent;}
  });
  const loader = Object.assign(new Actual(),{cwd,agentDir, settingsManager:{isProjectTrusted:()=>trusted}});
  for (const method of ["discoverSystemPromptFile","discoverAppendSystemPromptFile"]) {
    probes.length=0;
    const selected=loader[method]();
    checks.observe(expr("piPromptOrigin",trusted,present,globalPresent),
      !selected ? "absent" : selected.startsWith(cwd+"/") ? "project" : "global");
    assert.equal(probes.some(p=>p.startsWith(cwd+"/")),trusted);
  }
};
const bools=[false,true];
async function run() {
  for (const [globalDir,projectDir] of [[undefined,undefined],["/global",undefined],["/global","/project"],["/global",""]]) {
    for (const globalPolicy of [undefined,"always","never","invalid"]) for (const projectPolicy of ["always","never"]) {
      const reads=[];
      const mgr=SettingsManager.fromStorage({withLock(scope,fn){
        reads.push(scope);
        fn(JSON.stringify(scope==="project" ? {sessionDir:projectDir,defaultProjectTrust:projectPolicy} :
          {sessionDir:globalDir,defaultProjectTrust:globalPolicy}));
      }});
      assert.deepEqual(reads,["global","project"]);
      const term="PiTrust.startup "+view(globalDir,globalPolicy)+" "+view(projectDir,projectPolicy);
      const dir=stockDir({},undefined,mgr);
      checks.observe("("+term+").1.toList.toArray",dir===undefined?[]:[dir]);
      checks.observe("("+term+").2",mgr.getDefaultProjectTrust());
    }
  }
  for(const trusted of bools) for(const p of bools) for(const g of bools) Prompt(trusted,p,g);
  for(const cached of [undefined,false,true]) for(const stored of [undefined,false,true]) {
    for(const start of bools) for(const atDecision of bools) for(const choice of ["headless","cancel","no","yes"]) {
      const trustStore={get:()=>stored??null};
      const cache=cached===undefined?new Map():new Map([[cwd,cached]]);
      const {projectTrusted,shouldResolveProjectTrust}=initial({},cache,()=>start,trustStore,cwd);
      let projectReads=0;
      const mgr=SettingsManager.fromStorage({withLock:(scope,fn)=>{
        if(scope==="project") projectReads++;
        fn(JSON.stringify(scope==="project"?{sessionDir:"/project-sessions"}:{}));
      }},{projectTrusted});
      const seen=[], kinds=[];
      const record=()=>{
        const trusted=mgr.isProjectTrusted();
        assert.equal(mgr.getSessionDir(),trusted?"/project-sessions":undefined);
        if(!trusted) assert.equal(projectReads,0);
        seen.push(trusted);
        kinds.push(projectKinds(mgr));
      };
      const loader=Object.assign(new Loader(),{settingsManager:mgr,
        loadCurrentExtensionSet:async()=>{record();return {extensions:[]};},
        packageManager:{resolve:async()=>{record();throw stop;}}});
      const resolve=load(declarations(project,["resolveProjectTrusted","selectProjectTrustOption",
        "saveProjectTrustPromptResult","formatProjectTrustPrompt"]),"resolveProjectTrusted",{
          CONFIG_DIR_NAME,APP_NAME:"Pi",SETTINGS_DEFAULTS,hasTrustRequiringProjectResources:()=>atDecision,
          emitProjectTrustEvent:async()=>({errors:[]}),
          getProjectTrustOptions:()=>[false,true].map(trusted=>({label:trusted?"yes":"no",trusted,updates:[]}))
        });
      const resolveProjectTrust=({extensionsResult})=>resolve({cwd,extensionsResult,trustStore,
        defaultProjectTrust:mgr.getDefaultProjectTrust(),projectTrustContext:{hasUI:choice!=="headless",ui:{select:async()=>choice}}});
      await assert.rejects(loader.reload(shouldResolveProjectTrust?{resolveProjectTrust}:undefined),e=>e===stop);
      const term="PiTrust.phases "+option(cached)+" "+option(stored)+" "+
        [start,atDecision,choice!=="headless",choice==="yes"||choice==="no",choice==="yes"].join(" ");
      checks.observe("("+term+").toArray",seen);
      checks.observe("(("+term+").map piProjectAutoKinds).toArray",kinds);
    }
  }
  const store=core("trust-manager");
  const base="/user/work/project";
  const ancestors=[base,"/user/work","/user","/"];
  const host={join:path.posix.join,dirname:path.posix.dirname,CONFIG_DIR_NAME,
    resolvePath:path.posix.normalize,canonicalizePath:x=>x,pathsEqual:(a,b)=>path.posix.normalize(a)===path.posix.normalize(b)};
  const findNearest=load(declarations(store,["normalizeCwd","findTrustFileKeys","findNearestTrustEntry"]),
    "findNearestTrustEntry",host);
  const asList=xs=>"["+xs.join(", ")+"]";
  for(const local of [null,false,true]) for(const alias of [null,false,true]) for(const parent of [null,false,true]) {
    for(const rootValue of [false,true]) {
      const data={[base]:local, [base+"/."]:alias, "/user/work":parent, "/":rootValue,"/different":true};
      const actual=findNearest(data,base);
      const levels=[[local,alias],[parent],[],[rootValue]].map(row=>asList(row.map(v=>option(v??undefined))));
      checks.observe("(PiTrust.nearest "+asList(levels)+").toList.toArray",actual?[actual.decision]:[]);
    }
  }
  for(const fileName of ["settings.json","mcp.json","extensions","skills","prompts","themes","SYSTEM.md","APPEND_SYSTEM.md","AGENTS.md",""]) {
    for(const at of [undefined,...ancestors]) {
      const exists=new Set();
      if(fileName) exists.add(path.join(base,".pi",fileName));
      if(at) exists.add(path.join(at,".agents","skills"));
      const probed=[];
      const probe=load(declarations(store,["TRUST_REQUIRING_PROJECT_CONFIG_RESOURCES","hasTrustRequiringProjectResources"]),
        "hasTrustRequiringProjectResources",{...host,process:{env:{HOME:"/user"}},existsSync:p=>{probed.push(p);return exists.has(p);}});
      const sample=ancestors.map(dir=>"("+[dir==="/user",dir===at].join(", ")+")");
      checks.observe("PiTrust.protectedResources "+asList(fileName?[literal(fileName)]:[])+" "+asList(sample),probe(base));
      assert.ok(!probed.includes("/user/.agents/skills"));
    }
  }
  const interactive=file("coding-agent/src/modes/interactive/interactive-mode.ts");
  for(const same of bools) for(const trusted of bools) for(const protectedNow of bools) {
    for(const stored of [undefined,false,true]) for(const readOk of bools) for(const writeOk of bools) {
      let writes=0, warnings=0;
      class Store {
        get(dir) {assert.equal(dir,cwd); if(!readOk) throw Error("read"); return stored??null;}
        set(dir,v) {assert.equal(dir,cwd); assert.equal(v,true); if(!writeOk) throw Error("write"); writes++;}
      }
      const Mode=methods(interactive,["maybeSaveImplicitProjectTrustAfterReload"],{
        ProjectTrustStore:Store,hasTrustRequiringProjectResources:()=>protectedNow
      });
      const mode=Object.assign(new Mode(),{autoTrustOnReloadCwd:same?cwd:"/another",sessionManager:{getCwd:()=>cwd},
        settingsManager:{isProjectTrusted:()=>trusted},runtimeHost:{services:{agentDir}},showWarning:()=>warnings++});
      const saved=mode.maybeSaveImplicitProjectTrustAfterReload();
      assert.equal(writes,Number(saved));
      const observed=saved?"saved":warnings?"error":mode.autoTrustOnReloadCwd===undefined?"existing":"skip";
      checks.observe(expr("piReloadOutcome",same,trusted,protectedNow,readOk,stored!==undefined,writeOk),observed);
    }
  }
  console.log("Pi project trust observations:",checks.write());
}
run().catch(err=>{console.error(err);process.exitCode=1;});
