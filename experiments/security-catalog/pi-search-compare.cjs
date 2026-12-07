// Real tool bodies, tool manager and PATH probes. All host effects, including
// installation, terminate in recorders. Each Lean row compares an ordered trace.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const [compiler,pi,out]=process.argv.slice(2);
const {file,declarations,load}=require("./source-fixture.cjs")(compiler,pi);
const mgr=file("coding-agent/src/utils/tools-manager.ts");
const m=declarations(mgr,["TOOLS","TERMUX_PACKAGES","getReleaseTarget","isOfflineModeEnabled","commandExists","getToolPath","ensureTool"]);
const q=JSON.stringify, rows=["import PiSearchAuthority","open HarnessSecurity PiSearchAuthority"];
const modes=["cache","path","alias","offline","install","noInstall","absentDir","file","lateAbort",
  "preAbort","probeAbort","inGit","anchor","case","windows","windowsPattern","matcherError"];
async function run(name,mode) {
  const bin=name==="grep"?"rg":"fd", find=name==="find";
  const win=["windows","windowsPattern","matcherError"].includes(mode);
  const p=win?path.win32:path.posix, cwd=win?"C:\\work":"/work";
  const search="src[x]",dir=p.join(cwd,search),binDir=p.join(cwd,"bin"),local=p.join(binDir,bin+(win?".exe":""));
  const ctl=new AbortController(),trace=[];
  const isCached=!["path","alias","offline","install","noInstall"].includes(mode);
  const alias=mode==="path"?bin:mode==="alias"?(find?"fdfind":"rg"):null;
  const ensure=load(m,"ensureTool",{
    platform:()=>win?"win32":"linux",arch:()=>"x64",process:{env:{PI_OFFLINE:mode==="offline"?"1":""}},
    getBinDir:()=>binDir,join:p.join,existsSync(candidate){trace.push(".cachedFile "+q(candidate));return isCached;},
    spawnSync(exe,argv,opts){assert.deepEqual(argv,["--version"]);assert.equal(opts.stdio,"pipe");
      trace.push(".versionProbe "+q(exe));return exe===alias?{status:1}:{error:Error("absent")};},
    downloadTool:async tool=>{trace.push(".install "+q(tool));if(mode==="noInstall")throw Error("unavailable");return local;}
  });
  const suffix=find?"Find":"Grep", factory="create"+suffix+"ToolDefinition";
  const t=file("coding-agent/src/core/tools/"+name+".ts");
  const pat=mode==="case"?"./Src/*.TS":mode==="windowsPattern"?"src\\*.ts":
    ["anchor","matcherError"].includes(mode)?"./src/*.ts":"*.ts";
  const gitRoot=mode==="inGit"?p.join(cwd,".git"):null;
  const settings={DEFAULT_MAX_BYTES:1024,GREP_MAX_LINE_LENGTH:100,[name+"Renderers"]:{},[name+"Schema"]:{},
    ensureTool:async tool=>{const exe=await ensure(tool);if(mode==="lateAbort")ctl.abort();return exe;},
    process:{platform:win?"win32":"linux"},path:p,resolveToCwd:(s,base)=>p.resolve(base,s),
    pathExists:async v=>{trace.push(".gitAccess "+q(v));if(mode==="probeAbort")ctl.abort();return v===gitRoot;},
    fsStat:async v=>{trace.push(".stat "+q(v));if(mode==="absentDir")throw Error("stat");return {isDirectory:()=>mode!=="file"};},
    Minimatch:class {constructor(){if(mode==="matcherError") throw Error("matcher");}},
    spawn(exe,argv,opts){assert.deepEqual(opts.stdio,["ignore","pipe","pipe"]);
      trace.push(".spawn ⟨"+q(exe)+",["+argv.map(q).join(",")+"],"+(opts.cwd?"some "+q(opts.cwd):"none")+"⟩");
      throw Error("recorded search launch");}
  };
  const make=load(declarations(t,["DEFAULT_LIMIT",name+"ToolSystemPromptContribution","default"+suffix+"Operations",factory]),factory,settings);
  if(mode==="preAbort")ctl.abort();
  const args={path:search,pattern:pat,context:2.9,glob:"!././src/*",literal:true,ignoreCase:true,limit:1.9};
  await make(cwd).execute("occ",args,ctl.signal,undefined,{cwd}).catch(()=>{});
  await new Promise(resolve=>setImmediate(resolve));
  const ancestors=[];for(let d=dir;;d=p.dirname(d)){ancestors.push(d);if(p.dirname(d)===d)break;}
  const unary=(samples,main,base)=>"(fun x => "+samples.map(s=>"if x == "+q(s)+" then "+q(main(s))+" else ").join("")+base+")";
  const parent=unary(ancestors,p.dirname,"x");
  const joinPairs=[[binDir,bin+(win?".exe":"")],...ancestors.map(d=>[d,".git"])];
  const join="(fun x y => "+joinPairs.map(([a,b])=>"if x == "+q(a)+" && y == "+q(b)+" then "+q(p.join(a,b))+" else ").join("")+'""'+")";
  const paths="(⟨"+win+', "", id, (fun a _ => a), (fun _ => none), (fun _ => false), (fun _ => '+q(dir)+"), "+parent+"⟩ : PiStockWrite.Paths)";
  const os="⟨"+[join,q(binDir),q(binDir),win,"(fun _ => "+isCached+")",alias?"(fun x => x == "+q(alias)+")":"(fun _ => false)",
    mode!=="offline",mode==="install",gitRoot?"(fun x => x == "+q(gitRoot)+")":"(fun _ => false)",
    "(fun _ => "+(mode==="absentDir"?"none":"some "+(mode!=="file"))+")","String.toLower"].join(",")+"⟩";
  const a="⟨"+[q(search),q(pat),q(args.glob),true,true,2,q("2")].join(",")+"⟩";
  const timing="⟨"+[mode==="preAbort",mode==="lateAbort",mode==="probeAbort",mode!=="matcherError"].join(",")+"⟩";
  rows.push("#guard run ⟨"+q(cwd)+",fun _ => 1,fun _ => 1⟩ "+paths+" "+os+" ."+name+" "+a+" "+timing+" 10 true == ["+trace.join(",")+"]");
  return trace.some(e=>e.startsWith(".spawn"));
}
(async()=>{
  let launched=0;
  for(const name of ["grep","find"])for(const mode of modes)launched+=Number(await run(name,mode));
  assert.ok(launched>0);fs.writeFileSync(path.join(out,"PiSearchObservations.lean"),rows.join("\n")+"\n");
  console.log((rows.length-2)+" Pi search dispatch traces; "+launched+" captured search submissions");
})().catch(e=>{console.error(e);process.exitCode=1;});
