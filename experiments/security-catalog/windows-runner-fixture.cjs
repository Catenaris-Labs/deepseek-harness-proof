const assert = require("node:assert/strict");
const path = require("node:path").win32;

module.exports = async function compare(compiler,dsh,deliveries,sids,remember,guard) {
  const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const tree = file("sandbox/sandbox-windows-acl/src/runner.ts");
  const code = declarations(tree,["parseArgs","requireDirectory","main"]);
  const boundary = file("sandbox/sandbox-windows-acl/src/path-boundary.ts");
  const paths = declarations(boundary,["containsDirectory","isTempRootInsideWorkspace","assertTempRootOutsideWorkspace"]);
  const q = JSON.stringify, list = xs=>"["+xs.map(q).join(",")+"]";
  const opt = x=>x==null?"none":"(some "+q(x)+")";
  const command = ["fixture-shell","-Command","记录 -- / 私有"];
  const root = "C:\\Work", temp = "C:\\Temp\\private";
  const profile = (mode,flags=[])=>["--workspace",root,"--temp",temp,"--mode",mode,...flags];
  const stock = profile("workspace-write",["--write-sid",sids.workspaceWriteSid(root),"--temp-write-sid",sids.tempWriteSid(temp)]);
  const cases = deliveries.map(args=>[args,{}]);
  for (const args of [profile("read-only"), profile("workspace-write"),stock]) {
    for (const opts of [{},{pipe:true},{noWork:true},{noTemp:true},{inside:true},{console:false},
        {init:false},{setTMP:false},{setTEMP:false},{newDir:false}]) cases.push([args,opts]);
  }
  for(const args of [profile("read-only",["--write-sid",sids.workspaceWriteSid(root)]),
    profile("workspace-write",["--write-sid",sids.workspaceWriteSid(root)]),
    profile("workspace-write",["--write-sid",sids.workspaceWriteSid(root),"--temp-write-sid","invalid-fixture"])]) {
    cases.push([args,{}]);
  }
  for (const [policy,overrides] of cases) {
    const opts={console:true,init:true,setTMP:true,setTEMP:true,newDir:true,pipe:false,...overrides};
    const cwd=policy[1], dir=policy[3], fresh=dir+"\\dsh-recording";
    for (const value of [dir,fresh]) remember(value,true);
    remember(cwd);
    const pathOps=load(paths,"({isTempRootInsideWorkspace,assertTempRootOutsideWorkspace})",{
      relative:path.relative,sep:path.sep,isAbsolute:path.isAbsolute,
      realpathSync:{native:p=>opts.inside && p===dir?path.join(cwd,"mapped"):p}
    });
    const outside=!pathOps.isTempRootInsideWorkspace(cwd,dir);
    let cfg,child;
    const envWrites=[];
    class Stop extends Error {}
    class Sandbox {
      constructor(options){cfg=options;}
      async init(){if(!opts.init)throw new Stop();}
      spawn(spec){
        assert.equal(spec.stdio,"inherit");assert.equal(child,undefined);
        assert.deepEqual(envWrites,cfg.tempDir===null?[]:[["TMP",cfg.tempDir],["TEMP",cfg.tempDir]]);
        child=spec;
        return {wait:async()=>({exitCode:0})};
      }
      dispose(){}
    }
    const directory=p=>p===cwd?!opts.noWork:p===dir?!opts.noTemp:false;
    const argv=[...policy,"--",...command];
    const main=load(code,"main",{...sids,AclSandbox:Sandbox,
      assertTempRootOutsideWorkspace:(r,t)=>{try{pathOps.assertTempRootOutsideWorkspace(r,t);}
        catch(e){if(outside)throw e;throw new Stop();}},
      existsSync:directory,statSync:p=>({isDirectory:()=>directory(p)}),
      fail:()=>{throw new Stop();},win32:async()=>({
        setConsoleCtrlHandler:()=>Number(opts.console),getLastError:()=>1,
        setEnvironmentVariableW:(k,v)=>{envWrites.push([k,v]);return Number(k==="TMP"?opts.setTMP:opts.setTEMP);}
      }),
      mkdtempSync:p=>{assert.equal(p,path.join(dir,"dsh-"));if(!opts.newDir)throw new Stop();return fresh;},
      join:path.join,process:{argv:["node","runner",...argv],env:{CONTROL:opts.pipe?"pipe":undefined},stderr:{write(){}}},
      SUBPROCESS_CONTROL_ENV:"CONTROL",SUBPROCESS_CONTROL_FD:5,closeSync:fd=>assert.equal(fd,5),rmSync:()=>{}
    });
    try {await main();}catch(e){if(!(e instanceof Stop))throw e;}
    const dh="(fun p => (p == "+q(cwd)+" && "+String(!opts.noWork)+") || (p == "+q(dir)+" && "+String(!opts.noTemp)+"))";
    const host="(⟨"+[dh,"fun _ _ => "+outside,opts.console,"fun _ => "+opt(opts.newDir?fresh:null),
      opts.init,opts.setTMP,opts.setTEMP,opts.pipe].join(",")+"⟩ : WindowsRunner.Host)";
    let result="none";
    if(child) {
      const actual="⟨"+[list(cfg.writableDirs),opt(cfg.tempDir),q(cfg.mode),opt(cfg.writeSid),opt(cfg.tempWriteSid),cfg.manageDacls].join(",")+"⟩";
      result="(some ⟨"+[actual,q(child.command),list(child.args),child.controlFileDescriptor!==undefined].join(",")+"⟩)";
    }
    guard("WindowsRunner.run "+host+" digest "+list(argv),result);
  }
  return cases.length;
};
