// Use the pinned store, UI option selector, startup resolver and lock package.
// All files are temporary; project resources are detected but never imported.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {execFileSync,execFile}=require("node:child_process");
const [compiler,pi,out,mode,...args]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,pi);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal}=require("./oracle.cjs");
const core=name=>file("coding-agent/src/core/"+name+".ts");
const paths=file("coding-agent/src/utils/paths.ts"),store=core("trust-manager"),prompt=core("project-trust");
const lockfile=require(require("./pi-lock-dependency.cjs")(pi));
const pathFns=["normalizeWindowsShellPath","normalizePath","resolvePath","canonicalizePath","getPlatformPathApi","getPathComparisonKey","pathsEqual"];
const pathBindings=load(declarations(paths,pathFns),"({resolvePath,canonicalizePath,pathsEqual})",{
  ...path,realpathSync:fs.realpathSync,nodeResolvePath:path.resolve,homedir:require("node:os").homedir,
  fileURLToPath:require("node:url").fileURLToPath});
const text=file("coding-agent/src/utils/text.ts");
const stripBom=load(declarations(text,["splitBom","stripBom"]),"stripBom");
const type=only(store,n=>ts.isClassDeclaration(n)&&n.name?.text==="ProjectTrustStore");
const fns=["normalizeCwd","findTrustFileKeys","findNearestTrustEntry","getProjectTrustParentPath","getProjectTrustOptions",
  "readTrustFile","writeTrustFile","acquireTrustLockSync","withTrustFileLock","TRUST_REQUIRING_PROJECT_CONFIG_RESOURCES","hasTrustRequiringProjectResources"];
const lib=load(declarations(store,fns)+"\n"+type.getText(),
  "({ProjectTrustStore,getProjectTrustOptions,hasTrustRequiringProjectResources})",{...fs,...path,...pathBindings,
    homedir:require("node:os").homedir,CONFIG_DIR_NAME:".pi",stripBom,lockfile});
const functions=["formatProjectTrustPrompt","selectProjectTrustOption","saveProjectTrustPromptResult","resolveProjectTrusted"];
const flow=load(declarations(prompt,functions),"({selectProjectTrustOption,saveProjectTrustPromptResult,resolveProjectTrusted})",{
  ...lib,APP_NAME:"Pi",CONFIG_DIR_NAME:".pi",SETTINGS_DEFAULTS:{defaultProjectTrust:"ask"}});
const Reload=methods(file("coding-agent/src/modes/interactive/interactive-mode.ts"),["maybeSaveImplicitProjectTrustAfterReload"],lib);
const ui=label=>({hasUI:true,ui:{select:async()=>label}});
const params=(dir,store,ctx)=>({cwd:dir,trustStore:store,projectTrustContext:ctx});
const list=xs=>"["+xs.join(",")+"]";
const entry=(k,v)=>"⟨"+literal(k)+","+(v===null?"none":"some "+v)+"⟩";
async function run() {
  if(mode==="--write"){new lib.ProjectTrustStore(args[0]).set(args[1],args[2]==="true");return;}
  if(mode==="--read"){
    const s=new lib.ProjectTrustStore(args[0]),dirs=args.slice(1);
    const result=[];
    const {observeProjectStartup}=require("./pi-extension-compare.cjs");
    for(const dir of dirs){
      const resolve=()=>flow.resolveProjectTrusted(params(dir,s,{hasUI:false}));
      const phases=await observeProjectStartup(dir,resolve);
      result.push([s.getEntry(dir),await resolve(),phases]);
    }
    console.log(JSON.stringify(result));return;
  }
  const root=fs.realpathSync(fs.mkdtempSync(path.join(out,"pi-trust-")));
  const agent=path.join(root,"agent"),parent=path.join(root,"project"),cwd=path.join(parent,"child"),sibling=path.join(parent,"sibling");
  const trustFile=path.join(agent,"trust.json"),alias=parent+"/./child",link=path.join(root,"linked-child");
  const s=new lib.ProjectTrustStore(agent);
  const defs=["open PiTrustStore",
    "private def key (s : String) := if s = "+literal(alias)+" then "+literal(cwd)+" else s",
    'private def cell (e : PiTrustStore.Entry) := #[e.path,(e.decision.map toString).getD "null"]',
    'private def view (xs : List PiTrustStore.Entry) := (xs.map cell).toArray'];
  const test=oracle(out,"PiTrustStoreObservations","PiTrustStore",defs);
  let seq=0,fileState;
  const define=(prefix,term)=>{const n=prefix+seq++;defs.push("private def "+n+" := "+term);return n;};
  const readRows=()=>Object.entries(JSON.parse(fs.readFileSync(trustFile,"utf8")));
  const compareFile=()=>test.observe("view "+fileState,readRows().map(([k,v])=>[k,String(v)]));
  const dirsOf=dir=>{const a=[];for(let k=dir; ;k=path.dirname(k)){a.push(k);if(k===path.dirname(k))return a;}};
  function reload(dirs=[cwd,sibling,parent]) {
    const observed=JSON.parse(execFileSync(process.execPath,[__filename,compiler,pi,out,"--read",agent,...dirs],{encoding:"utf8"}));
    for(const [i,[saved,allowed,phases]] of observed.entries()){
      const dir=dirs[i], result=define("saved","lookup key "+fileState+" "+list(dirsOf(dir).map(literal)));
      test.observe("("+result+".map cell).toList.toArray",saved?[[saved.path,String(saved.decision)]]:[]);
      const trusted="PiTrust.resolved ("+result+".bind PiTrustStore.Entry.decision) true false false false";
      test.observe(trusted,allowed);
      const candidate=path.join(dir,"fixture-extension.ts");
      test.observe('(#[(#[] : Array String),if '+trusted+' then #['+literal(candidate)+'] else #[]])',phases);
    }
  }
  async function choose(dir,label) {
    const d=fs.realpathSync(dir),p=path.dirname(d),hasParent=p!==d;
    const result=await flow.selectProjectTrustOption(dir,ui(label));
    if(result)flow.saveProjectTrustPromptResult(s,result);
    const updates=define("updates","plan "+[label,d,p].map(literal).join(" ")+" "+hasParent+" true");
    test.observe("view "+updates,(result?.updates||[]).map(v=>[v.path,String(v.decision)]));
    test.observe("ptChoice "+literal(label)+" "+literal(p)+" "+hasParent+" true",result?String(result.trusted):"unknown");
    fileState=define("file","if "+updates+".isEmpty then "+fileState+" else setMany key "+fileState+" "+updates);
    compareFile();
  }
  try {
    for(const dir of [cwd,parent,sibling]) {
      fs.mkdirSync(path.join(dir,".pi"),{recursive:true});
      fs.writeFileSync(path.join(dir,".pi","SYSTEM.md"),"fixture");
    }
    fs.symlinkSync(cwd,link,"dir");fs.mkdirSync(agent);
    const initial=[["2",true],["10",null],["012",false],[alias,false],[cwd,true],[root,null],[root+"/\uE000",false],[root+"/😀",true]];
    fs.writeFileSync(trustFile,JSON.stringify(Object.fromEntries(initial)));
    fileState=define("file","("+list(initial.map(([k,v])=>entry(k,v)))+" : List PiTrustStore.Entry)");
    reload();
    for(const choice of ["Trust (this session only)","Do not trust (this session only)","unknown","Do not trust",
      "Trust parent folder ("+parent+")","Trust"]){
      await choose(link,choice);reload();
    }
    const implicitDir=path.join(root,"fresh");
    fs.mkdirSync(path.join(implicitDir,".pi"),{recursive:true});
    fs.writeFileSync(path.join(implicitDir,".pi","SYSTEM.md"),"fixture");
    for(const same of [false,true,true]){
      const prior=s.get(implicitDir);
      const interactive=Object.assign(new Reload(),{autoTrustOnReloadCwd:same?implicitDir:undefined,
        sessionManager:{getCwd:()=>implicitDir},settingsManager:{isProjectTrusted:()=>true},
        runtimeHost:{services:{agentDir:agent}},showWarning:message=>assert.fail(message)});
      const saved=interactive.maybeSaveImplicitProjectTrustAfterReload();
      const action="(Source.reload "+literal(implicitDir)+" "+same+" true true true "+(prior!==null)+" true)";
      const batch=define("reloadBatch","batches ["+action+"]");
      test.observe("!("+batch+".isEmpty)",saved);
      fileState=define("file","history key "+fileState+" "+batch);
      compareFile();reload([implicitDir]);
    }
    const opts=lib.getProjectTrustOptions(path.parse(root).root,{includeSessionOnly:false});
    for(const label of ["Trust","Trust parent folder (/)","Trust (this session only)","Do not trust"]){
      const result=opts.find(o=>o.label===label);
      test.observe("ptChoice "+literal(label)+' "/" false false',result?String(result.trusted):"unknown");
    }
    // Two independent OS processes use the same proper-lockfile directory.
    // The model orders these disjoint commits either way; the actual end file
    // must retain both decisions and the preexisting rows.
    const write=(k,value)=>new Promise((resolve,reject)=>execFile(process.execPath,
      [__filename,compiler,pi,out,"--write",agent,k,String(value)],e=>e?reject(e):resolve()));
    for(const job of await Promise.allSettled([write(cwd,false),write(sibling,true)]))
      if(job.status==="rejected")throw job.reason;
    fileState=define("file","history key "+fileState+" [["+entry(cwd,false)+"],["+entry(sibling,true)+"]]");
    compareFile();reload();
    console.log("Project trust store observations:",test.write());
  } finally {fs.rmSync(root,{recursive:true,force:true});}
}
module.exports={lib,flow};
if(require.main===module)run().catch(e=>{console.error(e);process.exitCode=1;});
