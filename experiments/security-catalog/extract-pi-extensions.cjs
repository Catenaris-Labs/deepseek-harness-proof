// Preserve selection and cache branches. Map and path operations are modeled
// explicitly in PiExtensions.lean; the pinned call sites tie them to the loader.
const assert = require("node:assert/strict");
module.exports = function extract({ts, pi, decl, only, call, lower, write}) {
  const pkg = pi("coding-agent/src/core/package-manager.ts");
  const resources = pi("coding-agent/src/core/resource-loader.ts");
  const loader = pi("coding-agent/src/core/extensions/loader.ts");
  const info = pi("coding-agent/src/core/source-info.ts");
  const compact = n => n.getText().replace(/\s+/g,"");
  const body = (tree,name) => decl(tree,name).body;
  const verify = (node, snippets) => {
    const code = compact(node);
    for (const snippet of snippets) assert.ok(code.includes(snippet),snippet);
  };
  const rank = body(pkg,"resourcePrecedenceRank").statements;
  const rename = node => lower(node, Object.fromEntries(["source","scope","origin"].filter(k=>node.getText().includes("m."+k)).map(k=>["m."+k,k])));
  const lines = ["function piExtensionRank(source: string, scope: string, origin: string): number {",
    ...rank.slice(0,2).map(s=>"if ("+rename(s.expression)+") "+s.thenStatement.getText()),
    "const scopeBase = "+rename(decl(rank[2],"scopeBase").initializer)+";",
    "return "+rename(rank[3].expression)+";","}"];
  const builtin = decl(info,"BUILTIN_PATH_PREFIX").initializer.getText();
  lines.push("function piBuiltinPrefix(): string {return "+builtin+";}");
  verify(body(pkg,"addResource"),["if(!path)return;","if(!map.has(path)){map.set(path,{metadata,enabled});}"]);
  verify(body(pkg,"toResolvedPaths"),["resourcePrecedenceRank(a.metadata)-resourcePrecedenceRank(b.metadata)",
    "constpathKey=getResourcePathKey(entry.path);if(seen.has(pathKey))returnfalse;seen.add(pathKey);returntrue;",
    "extensions:mapToResolved(accumulator.extensions)"]);
  verify(body(resources,"mergePaths"),["for(constpof[...primary,...additional])","constresolved=this.resolveResourcePath(p);",
    "constpathKey=getResourcePathKey(resolved);if(seen.has(pathKey))continue;seen.add(pathKey);merged.push(resolved);"]);
  const owner = only(pkg,n=>ts.isClassDeclaration(n) && n.name?.text==="DefaultPackageManager");
  const resolve = body(owner,"resolve");
  verify(resolve,["constprojectSettings=this.settingsManager.getProjectSettings();",'for(constpkgofprojectSettings.packages??[])',
    'constprojectEntries=(projectSettings[resourceType]??[])asstring[];',"projectEnabled??isEnabledByOverrides("]);
  const seq=["this.resolvePackageSources(","this.resolveLocalEntries(","this.addAutoDiscoveredResources(","for(constnameofthis.builtinExtensions)"];
  const offsets=seq.map(token=>compact(resolve).indexOf(token));
  assert.ok(offsets.every((v,i)=>v>=0 && (!i || v>offsets[i-1])));
  assert.equal(compact(body(owner,"resolveLocalEntries").statements[0]),"if(entries.length===0)return;");
  verify(body(owner,"resolvePackageSources"),["for(const{pkg,scope}ofsources)","constmetadata:PathMetadata={source:sourceStr,scope,origin:\"package\"};"]);
  const pre = body(resources,"loadCurrentExtensionSet");
  verify(pre,["resolvedPaths.extensions.filter((r)=>r.enabled).map((r)=>r.path)",
    "this.mergePaths(cliEnabledExtensions,enabledExtensions)",".filter((path)=>!path.startsWith(BUILTIN_PATH_PREFIX))"]);
  assert.equal(compact(call(pre,"loadExtensionsCached")),"loadExtensionsCached(extensionPaths,this.cwd,this.eventBus)");
  const final = body(resources,"reload");
  verify(final,["returnresources.filter((r)=>r.enabled);","getEnabledResources(resources).map((r)=>r.path)",
    "constenabledExtensions=getEnabledPaths(resolvedPaths.extensions);","!path.startsWith(BUILTIN_PATH_PREFIX)||!this.disabledBuiltinExtensions.has(path.slice(BUILTIN_PATH_PREFIX.length))"]);
  assert.equal(compact(call(final,"this.loadFinalExtensionSet")),"this.loadFinalExtensionSet(extensionPaths,preTrustExtensions)");
  const selection = body(resources,"loadFinalExtensionSet");
  verify(selection,["!extension.path.startsWith(\"<inline:\")","getResourcePathKey(extension.resolvedPath)",
    "this.getExtensionPathKey(error.path)","constpathKey=this.getExtensionPathKey(path);","this.loadExtensionPaths(remainingPaths,preTrustExtensions?.runtime)"]);
  const keep = only(decl(selection,"remainingPaths"),ts.isReturnStatement).expression;
  lines.push("function piNewExtension(loaded: boolean, failed: boolean): boolean {return "+
    lower(keep,{"preloadedByPath.has(pathKey)":"loaded","failedPreloadPaths.has(pathKey)":"failed"})+";}");
  verify(body(resources,"loadExtensionPaths"),["paths.filter((path)=>!isBuiltinPath(path))","for(constpathofpaths.filter(isBuiltinPath))",
    "this.builtinExtensions.get(path.slice(BUILTIN_PATH_PREFIX.length))","if(!builtin){","loadExtensionFromFactory(builtin.factory,"]);
  verify(body(loader,"loadExtensionsCached"),["returnloadExtensionsInternal(paths,cwd,eventBus,runtime,true);"]);
  verify(body(loader,"loadExtensionsInternal"),["for(constextPathofpaths)","awaitloadExtension(extPath,resolvedCwd,resolvedEventBus,resolvedRuntime,cacheToken,"]);
  verify(body(loader,"loadExtension"),["constresolvedPath=resolvePath(extensionPath,cwd,{normalizeUnicodeSpaces:true});",
    "awaitloadExtensionModule(resolvedPath,cacheToken)","awaitinitializeExtension(factory,extensionPath,resolvedPath,cwd,eventBus,runtime)"]);
  const imp = body(loader,"loadExtensionModule");
  verify(imp,["if(isCurrentCacheToken(cacheToken)){constcachedFactory=extensionCache.get(extensionPath);if(cachedFactory){returncachedFactory;}}",
    "awaitjiti.import(canonicalizePath(extensionPath),{default:true})",'if(typeoffactory!=="function"){returnundefined;}',
    "if(isCurrentCacheToken(cacheToken)){extensionCache.set(extensionPath,factory);}"]);
  const token = only(body(loader,"isCurrentCacheToken"),ts.isReturnStatement).expression;
  lines.push("function piCurrentExtensionToken(present: boolean, sameDir: boolean, sameGeneration: boolean): boolean {return "+
    lower(token,{"cacheToken !== undefined":"present","extensionCacheCwd === cacheToken.cwd":"sameDir",
      "extensionCacheGeneration === cacheToken.generation":"sameGeneration"})+";}");
  write(lines.join("\n")+"\n");
};
