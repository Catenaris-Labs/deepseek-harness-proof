// Run the pinned createRuntime closure to its service boundary. Keep the
// process Map and the resolver callbacks alive across multiple invocations.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const [compiler,pi,out]=process.argv.slice(2);
const {file,load,methods}=require("./source-fixture.cjs")(compiler,pi);
const {decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const {lib,flow}=require("./pi-trust-store-compare.cjs");
const {observeProjectStartup}=require("./pi-extension-compare.cjs");
const {literal,oracle}=require("./oracle.cjs");
const term=decl(file("coding-agent/src/main.ts"),"createRuntime").initializer.getText();
const defs=["open PiTrustCache",
  'private def value (s : State) (k : String) := ((s.cache k).map (fun r => verdict r.sample)).toList.toArray',
  'private def cachedBool (s : State) (k : String) := (s.cache k).map (fun r => verdict r.sample)',
  'private def emitted (r : Option Receipt) := (r.map (fun e => #[e.cwd,toString (verdict e.sample)])).toList.toArray'];
const test=oracle(out,"PiTrustCacheObservations","PiTrustCache",defs);
const opts=b=>b===null?"none":"(some "+b+")";
let serial=0;
async function exercise(root,store,keys,actions){
  const map=new Map(),issued=new Map(),writes=[];
  map.set=function(k,v){writes.push([k,String(v)]);return Map.prototype.set.call(this,k,v);};
  const barrier=Symbol("captured stock services options");
  const reads=[];
  const tracked={get(k){reads.push(k);return store.get(k);},setMany:updates=>store.setMany(updates),set:(k,v)=>store.set(k,v)};
  let services,state="({} : State)";
  const runtime=load("const runtime="+term,"runtime",{
    parsed:{},projectTrustByCwd:map,trustStore:tracked,hasTrustRequiringProjectResources:lib.hasTrustRequiringProjectResources,
    resolveProjectTrusted:flow.resolveProjectTrusted, startupSettingsManager:{getDefaultProjectTrust:()=>"ask"},
    SettingsManager:{create:(cwd,agentDir,options)=>options},createAgentSessionServices:async options=>{services=options;throw barrier;},
    packageCommandOutput:"capture",onPackageProgress:()=>{},resolvedExtensionPaths:[],resolvedSkillPaths:[],
    resolvedPromptTemplatePaths:[],resolvedThemePaths:[],extensionFactories:[]});
  function advance(event,log){
    const name="action"+serial++;
    defs.push("private def "+name+" := step "+state+" ("+event+")");
    state=name+".1";
    test.observe("emitted "+name+".2",log);
    for(const key of keys)test.observe("value "+state+" "+literal(key),map.has(key)?[map.get(key)]:[]);
  }
  async function enter(ticket,k,checkImport=false){
    const cwd=keys[k],protectedAtStart=lib.hasTrustRequiringProjectResources(cwd),stored=store.get(cwd);
    const gate=Promise.withResolvers(),selected=Promise.withResolvers();
    const ctx={hasUI:true,ui:{select:async()=>{selected.resolve();return gate.promise;}}};
    const beforeReads=reads.length;
    await assert.rejects(runtime({cwd,agentDir:root,sessionManager:{},projectTrustContext:ctx}),e=>e===barrier);
    const diskReads=reads.slice(beforeReads);
    assert.ok(diskReads.length<=1 && diskReads.every(k=>k===cwd));
    test.observe("initialDiskRead (cachedBool "+state+" "+literal(cwd)+") "+protectedAtStart,diskReads.length===1);
    const callback=services.resourceLoaderReloadOptions?.resolveProjectTrust;
    const trusted=services.settingsManager.projectTrusted;
    test.observe("PiTrust.initial (cachedBool "+state+" "+literal(cwd)+") "+opts(stored)+" "+protectedAtStart,trusted);
    test.observe("piNeedsTrustDecision false ((cachedBool "+state+" "+literal(cwd)+").isSome) "+protectedAtStart,!!callback);
    if(checkImport){
      assert.equal(callback,undefined);
      const rounds=await observeProjectStartup(cwd,undefined,trusted);
      test.observe("if PiTrust.initial (cachedBool "+state+" "+literal(cwd)+") "+opts(stored)+" "+protectedAtStart+
        " then #[#["+literal(path.join(cwd,"fixture-extension.ts"))+"]] else #[#[]]",rounds);
    }
    if(callback)issued.set(ticket,{cwd,callback,gate,selected});
    advance(".enter "+ticket+" "+literal(cwd)+" "+protectedAtStart,[]);
  }
  async function invoke(t){
    const job=issued.get(t);
    job.stored=store.get(job.cwd);
    job.protectedNow=lib.hasTrustRequiringProjectResources(job.cwd);
    job.promise=job.callback({extensionsResult:undefined}).then(v=>({v}),err=>({err}));
    if(job.protectedNow && job.stored===null)await job.selected.promise;
  }
  async function finish(t,label,fail=false){
    const job=issued.get(t),start=writes.length;
    if(!job.promise)await invoke(t);
    if(fail)job.gate.reject(new Error("scheduled user-interface interruption"));else job.gate.resolve(label);
    const result=await job.promise;
    if(fail)assert.equal(result.err.message,"scheduled user-interface interruption");else assert.equal(typeof result.v,"boolean");
    const parent=path.dirname(fs.realpathSync(job.cwd));
    const sample="⟨"+[job.protectedNow,opts(job.stored),"true",literal(label),literal(parent),parent!==fs.realpathSync(job.cwd)].join(",")+"⟩";
    advance(".finish "+t+" "+(fail?"none":"(some "+sample+")"),writes.slice(start));
  }
  await actions({enter,invoke,finish});
}
// Exercise the interactive trust selector's actual save handler. The
// component and the TUI are replaced at the selection boundary.
function saveFromSelector(agentDir,cwd,label,trusted) {
  let selected,closed=false;
  const Interactive=methods(file("coding-agent/src/modes/interactive/interactive-mode.ts"),["showTrustSelector"],{
    ...lib,APP_NAME:"Pi",TrustSelectorComponent:class {constructor(options){selected=options;}}
  });
  const mode=Object.assign(new Interactive(),{sessionManager:{getCwd:()=>cwd},runtimeHost:{services:{agentDir}},
    settingsManager:{isProjectTrusted:()=>trusted},showStatus:()=>{},showSelector:draw=>draw(()=>{closed=true;})});
  mode.showTrustSelector();
  assert.equal(selected.projectTrusted,trusted);
  const choice=lib.getProjectTrustOptions(cwd).find(option=>option.label===label);
  assert.ok(choice);selected.onSelect(choice);assert.equal(closed,true);
}
async function main(){
  const root=fs.realpathSync(fs.mkdtempSync(path.join(out,"pi-process-trust-")));
  try{
    const a=path.join(root,"A"),b=path.join(root,"B"),alias=path.join(root,"alias");
    for(const p of [a,b]){fs.mkdirSync(path.join(p,".pi"),{recursive:true});fs.writeFileSync(path.join(p,".pi","SYSTEM.md"),"fixture");}
    fs.symlinkSync(a,alias,"dir");
    const store=new lib.ProjectTrustStore(path.join(root,"agent")),keys=[a,b,alias];
    await exercise(root,store,keys,async({enter,invoke,finish})=>{
      await enter(1,0);await invoke(1);await enter(2,0);await invoke(2);await enter(3,1);await invoke(3);
      await finish(2,"Trust (this session only)");await finish(3,"",true);
      saveFromSelector(path.join(root,"agent"),a,"Do not trust",true);
      assert.equal(store.get(a),false);await enter(4,0,true);
      await finish(1,"Do not trust (this session only)");await enter(5,0,true);
      await enter(6,2);await finish(6,"");await enter(7,2,true);
      await enter(8,1);fs.unlinkSync(path.join(b,".pi","SYSTEM.md"));await finish(8,"");await enter(9,1);
    });
    await exercise(root,store,keys,async({enter,finish})=>{
      await enter(1,0);await finish(1,"");await enter(2,0,true);await enter(3,1);
    });
    console.log("Pi process trust cache observations:",test.write());
  }finally{fs.rmSync(root,{recursive:true,force:true});}
}
main().catch(e=>{console.error(e);process.exitCode=1;});
