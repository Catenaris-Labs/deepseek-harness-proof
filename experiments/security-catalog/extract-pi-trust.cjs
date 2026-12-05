// Project startup, manager scopes and automatic discovery. Paths, returned
// settings values and filesystem observations are boundary inputs.
const assert = require("node:assert/strict");
module.exports = function extract({ts, pi, decl, only, call, lower, trustDefault, write}) {
  const main = pi("coding-agent/src/main.ts");
  const settings = pi("coding-agent/src/core/settings-manager.ts");
  const loader = pi("coding-agent/src/core/resource-loader.ts");
  const packages = pi("coding-agent/src/core/package-manager.ts");
  const init = (tree, name) => decl(tree, name).initializer;
  const statements = (tree, name) => decl(tree, name).body.statements;
  const compact = node => node.getText().replace(/\s+/g, "");
  const lines = [];
  function fn(name, params, type, expr) {
    lines.push("function "+name+"("+params+"): "+type+" { return "+expr+"; }");
  }
  assert.equal(compact(init(main,"startupSettingsManager")), "SettingsManager.create(cwd,agentDir)");
  const manager = only(settings,n=>ts.isClassDeclaration(n) && n.name?.text==="SettingsManager");
  const factory = decl(manager,"create");
  assert.equal(factory.parameters[2].initializer.getText(),"{}");
  assert.deepEqual(call(factory,"SettingsManager.fromStorageWithPaths").arguments.slice(0,2).map(compact),["storage","options"]);
  const constructor = only(manager,ts.isConstructorDeclaration);
  assert.ok(compact(constructor.body).includes("this.settings=deepMergeSettings(this.globalSettings,this.projectSettings);"));
  assert.equal(compact(init(decl(manager,"fromStorageWithPaths"),"projectLoad")),
    'SettingsManager.tryLoadFromStorage(storage,"project",projectTrusted)');
  const resolver = decl(pi("coding-agent/src/core/project-trust.ts"),"resolveProjectTrusted");
  assert.equal(compact(resolver.body.statements[1].thenStatement),"{returnoptions.trustStore.get(options.cwd)??true;}");
  assert.equal(compact(init(main,"runtimeSettingsManager")), "SettingsManager.create(cwd,agentDir,{projectTrusted})");
  assert.equal(compact(init(decl(settings,"fromStorageWithPaths"),"projectTrusted")), "options.projectTrusted??true");
  assert.equal(compact(init(main,"sessionDir")), "(parsed.sessionDir?normalizePath(parsed.sessionDir):undefined)??(envSessionDir?expandTildePath(envSessionDir):undefined)??startupSettingsManager.getSessionDir()");
  assert.equal(compact(init(decl(settings,"getSessionDir"),"sessionDir")), "this.settings.sessionDir");
  const policy = decl(settings,"getDefaultProjectTrust");
  assert.equal(init(policy,"value").getText(), "this.globalSettings.defaultProjectTrust");
  fn("piGlobalTrustPolicy","value: string","string",lower(policy.body.statements[1].expression,{
    "SETTINGS_DEFAULTS.defaultProjectTrust":trustDefault.initializer.getText()
  }));
  const runtime = decl(main,"createRuntime");
  assert.equal(compact(init(runtime,"cachedProjectTrust")), "projectTrustByCwd.get(cwd)");
  assert.equal(compact(decl(main,"projectTrustByCwd").initializer),"newMap<string,boolean>()");
  const options=only(runtime,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="resourceLoaderReloadOptions").initializer;
  assert.equal(compact(options.condition),"shouldResolveProjectTrust");
  assert.equal(compact(options.whenFalse),"undefined");
  const callback=options.whenTrue.properties[0];
  assert.equal(callback.name.getText(),"resolveProjectTrust");
  const statementsInCallback=callback.initializer.body.statements;
  assert.equal(statementsInCallback.length,3);
  const resolved=decl(callback,"trusted").initializer;
  assert.ok(ts.isAwaitExpression(resolved)&&resolved.expression.expression.getText()==="resolveProjectTrusted");
  assert.equal(compact(statementsInCallback[1]),"projectTrustByCwd.set(cwd,trusted);");
  assert.equal(compact(statementsInCallback[2]),"returntrusted;");
  const references=[];
  function uses(node){if(ts.isIdentifier(node)&&node.text==="projectTrustByCwd")references.push(node);ts.forEachChild(node,uses);}
  uses(main);
  assert.equal(references.length,3); // declaration, lookup and publication
  fn("piNeedsTrustDecision","overridePresent: boolean, cached: boolean, resources: boolean","boolean",
    lower(init(runtime,"shouldResolveProjectTrust"),{"parsed.projectTrustOverride === undefined":"!overridePresent",
      "cachedProjectTrust === undefined":"!cached","hasTrustRequiringResources":"resources"}));
  assert.equal(compact(init(runtime,"projectTrusted")),
    "shouldResolveProjectTrust?false:(cachedProjectTrust??parsed.projectTrustOverride??trustStore.get(cwd)??!hasTrustRequiringResources)");
  assert.equal(compact(call(runtime,"projectTrustByCwd.set")), "projectTrustByCwd.set(cwd,trusted)");
  assert.equal(compact(call(runtime,"startupSettingsManager.getDefaultProjectTrust")), "startupSettingsManager.getDefaultProjectTrust()");
  const pre = statements(loader,"loadProjectTrustExtensions");
  assert.deepEqual(pre.map(compact),["this.settingsManager.setProjectTrusted(false);","awaitthis.settingsManager.reload();",
    "returnthis.loadCurrentExtensionSet({includeInlineFactories:true});"]);
  const reload = statements(loader,"reload");
  const decision = reload.findIndex(s => ts.isIfStatement(s) && s.expression.getText()==="options?.resolveProjectTrust");
  assert.ok(decision >= 0);
  assert.deepEqual(reload[decision].thenStatement.statements.map(compact),[
    "preTrustExtensions=awaitthis.loadProjectTrustExtensions();",
    "constprojectTrusted=awaitoptions.resolveProjectTrust({extensionsResult:preTrustExtensions});",
    "this.settingsManager.setProjectTrusted(projectTrusted);"]);
  assert.equal(compact(reload[decision+1]),"awaitthis.settingsManager.reload();");
  assert.equal(compact(reload[decision+2]),"constresolvedPaths=awaitthis.packageManager.resolve();");
  const packageResolve = only(packages,n=>ts.isMethodDeclaration(n) && n.name.getText()==="resolve" &&
    n.body?.getText().includes("this.addAutoDiscoveredResources("));
  assert.equal(compact(init(packageResolve,"projectSettings")),"this.settingsManager.getProjectSettings()");
  assert.equal(compact(call(packageResolve,"this.addAutoDiscoveredResources")),
    "this.addAutoDiscoveredResources(accumulator,globalSettings,projectSettings,globalBaseDir,projectBaseDir)");
  assert.ok(compact(decl(loader,"loadCurrentExtensionSet")).includes("constresolvedPaths=awaitthis.packageManager.resolve();"));
  const discover = decl(packages,"addAutoDiscoveredResources");
  assert.equal(compact(init(discover,"projectTrusted")),"this.settingsManager.isProjectTrusted()");
  const groups = discover.body.statements.filter(s => ts.isIfStatement(s) && s.expression.getText()==="projectTrusted");
  const kinds = groups.flatMap(s => Array.from(s.thenStatement.statements, stmt => {
    const args = call(stmt,"addResources").arguments;
    const kind = args[0].text;
    assert.equal(args[1].arguments[0].getText(),"projectDirs."+kind);
    assert.equal(args[2].getText(),"projectMetadata");
    return kind;
  }));
  assert.deepEqual(kinds,["extensions","skills","prompts","themes"]);
  fn("piProjectAutoKinds","projectTrusted: boolean","string[]","projectTrusted ? "+JSON.stringify(kinds)+" : []");
  assert.equal(compact(init(discover,"projectAgentsSkillDirs")),
    "projectTrusted?collectAncestorAgentsSkillDirs(this.cwd).filter((dir)=>!pathsEqual(dir,userAgentsSkillsDir)):[]");
  const prompts = ["discoverSystemPromptFile","discoverAppendSystemPromptFile"].map(name => {
    const body = statements(loader,name);
    assert.equal(compact(body[1].thenStatement),"{returnprojectPath;}");
    assert.equal(compact(body[3].expression),"existsSync(globalPath)");
    assert.equal(compact(body[3].thenStatement),"{returnglobalPath;}");
    assert.equal(compact(body[4]),"returnundefined;");
    return lower(body[1].expression,{"this.settingsManager.isProjectTrusted()":"trusted","existsSync(projectPath)":"present"});
  });
  assert.equal(prompts[0],prompts[1]);
  fn("piPromptOrigin","trusted: boolean, present: boolean, globalPresent: boolean","string",
    "("+prompts[0]+') ? "project" : globalPresent ? "global" : "absent"');
  const store = pi("coding-agent/src/core/trust-manager.ts");
  const keys = decl(store,"findTrustFileKeys");
  assert.equal(compact(keys.body),"{returnObject.keys(data).filter((key)=>pathsEqual(key,path));}");
  const nearest = decl(store,"findNearestTrustEntry");
  assert.equal(compact(init(nearest,"currentDir")),"normalizeCwd(cwd)");
  const loop = only(nearest,ts.isWhileStatement).statement.statements;
  assert.equal(compact(loop[0]),"for(constkeyoffindTrustFileKeys(data,currentDir)){constvalue=data[key];if(value===true||value===false){return{path:key,decision:value};}}");
  assert.deepEqual(loop.slice(1).map(compact),["constparentDir=dirname(currentDir);","if(parentDir===currentDir){returnnull;}","currentDir=parentDir;"]);
  const protectedNames=init(store,"TRUST_REQUIRING_PROJECT_CONFIG_RESOURCES").expression.elements.map(n=>n.text);
  fn("piTrustFiles","","string[]",JSON.stringify(protectedNames));
  const probe=decl(store,"hasTrustRequiringProjectResources");
  assert.equal(compact(probe.body.statements[4].expression),
    "TRUST_REQUIRING_PROJECT_CONFIG_RESOURCES.some((entry)=>existsSync(join(configDir,entry)))");
  const walk=only(probe,ts.isWhileStatement).statement.statements;
  assert.equal(compact(walk[1].expression),"!pathsEqual(agentsSkillsDir,userAgentsSkillsDir)&&existsSync(agentsSkillsDir)");
  assert.deepEqual(walk.slice(2).map(compact),["constparentDir=dirname(currentDir);","if(parentDir===currentDir){returnfalse;}","currentDir=parentDir;"]);
  const interactive = pi("coding-agent/src/modes/interactive/interactive-mode.ts");
  assert.equal(compact(call(interactive,"this.maybeSaveImplicitProjectTrustAfterReload")),"this.maybeSaveImplicitProjectTrustAfterReload()");
  const marker = init(main,"autoTrustOnReloadCwd");
  assert.equal(compact(marker),"parsed.projectTrustOverride===undefined&&!hasTrustRequiringProjectResources(sessionCwd)?sessionCwd:undefined");
  const save = statements(interactive,"maybeSaveImplicitProjectTrustAfterReload");
  const same = lower(save[1].expression,{"this.autoTrustOnReloadCwd !== cwd":"!same"});
  const enabled = lower(save[2].expression,{"this.settingsManager.isProjectTrusted()":"trusted",
    "hasTrustRequiringProjectResources(cwd)":"protectedNow"});
  const attempt = save[4].tryBlock.statements;
  assert.equal(compact(attempt[0].expression),"trustStore.get(cwd)!==null");
  assert.equal(compact(attempt[0].thenStatement),"{this.autoTrustOnReloadCwd=undefined;returnfalse;}");
  assert.deepEqual(attempt.slice(1).map(compact),["trustStore.set(cwd,true);","this.autoTrustOnReloadCwd=undefined;","returntrue;"]);
  assert.equal(compact(save[4].catchClause.block.statements.at(-1)),"returnfalse;");
  fn("piReloadOutcome","same: boolean, trusted: boolean, protectedNow: boolean, readOk: boolean, hasSaved: boolean, writeOk: boolean","string",
    "("+same+" || "+enabled+') ? "skip" : !readOk ? "error" : hasSaved ? "existing" : writeOk ? "saved" : "error"');
  write(lines.join("\n")+"\n");
};
