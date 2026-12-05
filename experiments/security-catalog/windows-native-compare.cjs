// No native bindings are loaded. The original TypeScript operates on recording
// Win32 functions, real Buffer layouts and distinct synthetic pointer values.
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const [compiler,dsh,out] = process.argv.slice(2);
require("./extract-windows-native.cjs")(compiler,dsh,out);
const {file,declarations,load} = require("./source-fixture.cjs")(compiler,dsh);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const acl = n=>file("sandbox/sandbox-windows-acl/src/"+n+".ts");
const native = n=>file("subprocess/win32-process/src/"+n+".ts");
const getAbi = tree=>load(tree.getText(),"exports");
const tokenAbi=getAbi(acl("win32-abi")), jobAbi=getAbi(native("abi"));
const tokenTree=acl("token"), processTree=native("process"), boxTree=acl("index");
const funcs = (tree,names,env)=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
class Fault extends Error {}
const fail=()=>{throw new Fault();};
const slot=()=>({value:null});
const ffi={allocPtrSlot:slot,allocUint32:slot,decodePtr:s=>s.value,decodeUint32:s=>s.value,
  ptrAddress:BigInt,isNullPtr:x=>x==null,throwLastError:fail,throwWin32:fail};
const {buildExplicitAccess}=funcs(acl("acl"),["buildExplicitAccess"],{abi:tokenAbi,...ffi});
const tokenFns=funcs(tokenTree,["buildRestrictingSids","createRestrictedToken","restrictTokenIntegrity",
  "setTokenDefaultDaclGrant"],{abi:tokenAbi,...ffi,buildExplicitAccess,decodePtrAt:(b,i)=>b.readBigUInt64LE(i)});
const program=declarations(processTree,["quoteArg","buildCommandLine","createKillOnCloseJob","closeBestEffort",
  "createRestrictedProcess","spawnJobProcess","spawnInheritedJobProcess"]);
const originalBox=only(boxTree,n=>ts.isClassDeclaration(n)&&n.name?.getText()==="AclSandbox");
const q=JSON.stringify, list=xs=>"["+xs.join(",")+"]", strings=xs=>list(xs.map(q));
const opt=(x,fn=String)=>x==null?"none":"(some "+fn(x)+")";
const record=xs=>"⟨"+xs.join(",")+"⟩";
const pair=xs=>"("+xs.join(",")+")";
const sidFunctions=funcs(acl("workspace-sid"),["workspaceWriteSid","tempWriteSid"],{createHash});
const boundaryFns=funcs(acl("path-boundary"),["containsDirectory","assertPrivateTempDisjoint","isTempRootInsideWorkspace","assertTempRootOutsideWorkspace"],
  {relative:path.win32.relative,isAbsolute:path.win32.isAbsolute,sep:path.win32.sep,realpathSync:{native:x=>x}});
const runnerCode=declarations(acl("runner"),["parseArgs","requireDirectory","main"]);
const lean=["import WindowsNative","open HarnessSecurity HarnessSecurity.WindowsNative"];
const messages=new Map();
function remember(text) {
  const input=Buffer.from(text,"utf8"), digest=createHash("sha256").update(input).digest();
  const bytes=buf=>"(ByteArray.mk #["+Array.from(buf).join(",")+"])";
  messages.set(bytes(input),bytes(digest));
}
let serial=0, checks=0;
function guard(term,value){lean.push("#guard ("+term+") == "+value);checks++;}
async function compare(mode,fault,variant) {
  const id="native"+serial++, seed=serial*32;
  const v=n=>BigInt(seed+n);
  const cwd="C:\\Work Area", root="C:\\Work Area", dir="C:\\Temp\\Fixture";
  const cmd=variant%2?"C:\\Fixture Shell\\shell.exe":"fixture.exe";
  const args=["", "ordinary", "two words", "内存 "+variant, "end slash \\", "quote\\\"here","a\tb", "\u00a0", "..\\a"];
  const pipe=variant%2===1, wrap=mode!=="read-only", managed=mode==="managed";
  const workSid=sidFunctions.workspaceWriteSid(root),tempSid=sidFunctions.tempWriteSid(dir);
  remember(root);remember("temp\0"+dir);
  const cfg={mode:wrap?"workspace-write":"read-only",writableDirs:wrap?[root]:[],tempDir:wrap?dir:null,
    manageDacls:!managed,...wrap?{writeSid:workSid,tempWriteSid:tempSid}:{}};
  const parent=v(1), logon=v(2), world=v(3), low=v(4), workspace=v(5), temp=v(6), restricted=v(7);
  const job=v(8),proc=v(9),thread=v(10),pid=seed+11;
  const trace={};
  const sourceEvents=[];
  function mark(name,value) {
    assert.equal(trace[name],undefined);
    trace[name]=value;sourceEvents.push(name);
  }
  let mergedSid;
  const api={
    getLastError:()=>1,localFree:()=>null,closeHandle:h=>Number(h!==parent||fault!=="close-parent"),
    convertStringSidToSidW(s,slot){assert.ok(s===workSid||s===tempSid);slot.value=s===workSid?workspace:temp;return 1;},
    createRestrictedToken(p,flags,disable,ds,deleted,ps,count,b,slot){
      assert.deepEqual([disable,ds,deleted,ps],[0,null,0,null]);
      const sids=[];
      for(let i=0;i<count;i++){
        sids.push(Number(b.readBigUInt64LE(16*i)));assert.equal(b.readBigUInt64LE(16*i+8),0n);
      }
      mark("mint",[Number(p),flags,sids]);slot.value=fault==="null-token"?null:restricted;
      return fault==="create-token"?0:1;
    },
    getLengthSid:s=>{assert.equal(s,low);return fault==="low-prepare"?0:12;},
    getTokenInformation(t,kind,b,_n,needed){
      assert.equal(t,restricted);assert.equal(kind,tokenAbi.TokenDefaultDacl);
      needed.value=fault==="dacl-prepare"?0:8;
      if(b)b.writeBigUInt64LE(v(12));return Number(b!==null);
    },
    setEntriesInAclW(count,b,old,out){
      assert.equal(count,1);assert.equal(old,v(12));assert.equal(b.readUInt32LE(0),tokenAbi.FILE_ALL_ACCESS);
      assert.equal(b.readUInt32LE(4),tokenAbi.GRANT_ACCESS);
      mergedSid=b.readBigUInt64LE(40);out.value=v(13);return 0;
    },
    setTokenInformation(t,kind,b){
      if(kind===tokenAbi.TokenIntegrityLevel){
        assert.equal(b.readUInt32LE(8),tokenAbi.SE_GROUP_INTEGRITY);
        mark("integrity",[Number(t),Number(b.readBigUInt64LE(0))]);return Number(fault!=="low-set");
      }
      assert.equal(kind,tokenAbi.TokenDefaultDacl);assert.equal(b.readBigUInt64LE(0),v(13));
      mark("dacl",[Number(t),Number(mergedSid)]);return Number(fault!=="dacl-set");
    },
    createJobObjectW:()=>fault==="job"?null:job,
    setInformationJobObject(j,kind,b){
      assert.equal(kind,jobAbi.JobObjectExtendedLimitInformation);
      mark("job",[Number(j),b.readUInt32LE(jobAbi.JOBOBJECT_EXTENDED_LIMIT_FLAGS_OFFSET)]);
      return Number(fault!=="limit");
    },
    setHandleInformation:(_h,_mask,flags)=>Number(flags===0||fault!=="inherit"),
    createProcessAsUserW(t,app,line,pa,ta,inherit,flags,env,wd){
      assert.deepEqual([app,pa,ta,inherit,env],[null,null,null,1,null]);
      mark("create",[Number(t),line,wd,flags]);return Number(fault!=="create-process");
    },
    assignProcessToJobObject(j,p){
      mark("assign",[Number(j),Number(p),Number(thread)]);return Number(fault!=="assign");
    },
    resumeThread(t){assert.equal(t,thread);mark("resume",Number(t));return fault==="resume"?0xffffffff:1;},
    terminateProcess:()=>1
  };
  const handles={stdin:v(14),stdout:v(15),stderr:v(16)};
  const binding={
    ...ffi,abi:jobAbi,freeNative(){},allocStartupInfo:slot,allocProcessInfo:slot,
    inheritedStandardHandles(_api,fd){
      if(fault==="stdio")fail();
      assert.equal(fd,pipe?7:undefined);
      return pipe?{...handles,control:{handle:v(17),fileDescriptor:fd}}:handles;
    },
    inheritedControlStdio:()=>Buffer.from([7]),requireKoffi:()=>({alloc:slot,encode(){}}),
    encodeStartupInfo(_s,x){
      assert.equal(x.hStdOutput,handles.stdout);
      assert.equal(x.lpReserved2!==undefined,pipe);
    },
    decodeProcessInfo(){
      if(fault==="decode")fail();
      return {hProcess:fault==="null-process"?null:proc,hThread:fault==="null-thread"?null:thread,dwProcessId:pid};
    }
  };
  const spawnInheritedJobProcess=load(program,"spawnInheritedJobProcess",binding);
  const spawnFns=funcs(acl("spawn"),["spawnSandboxedInherited"],{spawnInheritedJobProcess});
  const isDir=p=>!(fault==="missing-root" && p===root || fault==="missing-temp" && p===dir);
  const physical=p=>{
    if(fault==="realpath")fail();
    if(p===dir && fault==="same")return root;
    if(p===dir && fault==="below")return path.win32.join(root,"child");
    if(p===root && fault==="above")return path.win32.join(dir,"child");
    return p;
  };
  const relation=(a,b)=>fault==="realpath"?undefined:path.win32.relative(physical(a),physical(b));
  const innerPaths=funcs(acl("path-boundary"),["containsDirectory","assertPrivateTempDisjoint"],
    {relative:path.win32.relative,isAbsolute:path.win32.isAbsolute,sep:path.win32.sep,realpathSync:{native:physical}});
  const env={...ffi,...tokenFns,...spawnFns,abi:tokenAbi,Win32Error:Fault,win32:async()=>api,
    openCurrentProcessToken:()=>parent,findLogonSid:()=>{if(fault==="before")fail();return logon;},
    makeWellKnownSid:(_api,type)=>type===tokenAbi.WinLowLabelSid?low:world,
    resolve:path.win32.resolve,existsSync:isDir,statSync:p=>({isDirectory:()=>isDir(p)}),
    ...innerPaths,waitForExit:()=>0,grantWrite(){},revokeWrite(){},process:{cwd:()=>cwd}
  };
  const Box=load(declarations(boxTree,["freeSidBestEffort"])+"\n"+originalBox.getText(),"AclSandbox",env);
  let box,publishedToken;
  const writes=[];
  class RecordingSandbox extends Box {
    constructor(config) {
      super(config);box=this;
      assert.deepEqual(config,cfg);
    }
    async init(){await super.init();publishedToken=this.token;}
    spawn(options){
      assert.deepEqual(writes,wrap?[["TMP",dir],["TEMP",dir]]:[]);
      const child=super.spawn(options);mark("returned",child.pid);return child;
    }
  }
  const parentDir=path.win32.dirname(dir);
  const raw=["--workspace",root,"--temp",managed?dir:parentDir,"--mode",cfg.mode,
    ...managed?["--write-sid",workSid,"--temp-write-sid",tempSid]:[],"--",cmd,...args];
  const runner=load(runnerCode,"main",{
    ...sidFunctions,...boundaryFns,AclSandbox:RecordingSandbox,fail,
    existsSync:()=>true,statSync:()=>({isDirectory:()=>true}),
    mkdtempSync(prefix){assert.equal(prefix,path.win32.join(parentDir,"dsh-"));return dir;},
    join:path.win32.join,rmSync(){},closeSync(fd){assert.equal(fd,7);},
    process:{argv:["node","runner",...raw],env:pipe?{CONTROL:"pipe"}:{},stderr:{write(){}}},
    SUBPROCESS_CONTROL_ENV:"CONTROL",SUBPROCESS_CONTROL_FD:7,
    win32:async()=>({setConsoleCtrlHandler:()=>1,setEnvironmentVariableW(k,v){writes.push([k,v]);return 1;}})
  });
  try {await runner();}
  catch(e) {
    const cleanup=e instanceof AggregateError && e.errors.every(error=>error instanceof Fault);
    const msg=String(e.message);
    const expectedDirectory=(fault==="missing-root"||fault==="missing-temp") && msg.includes("does not exist or is not a directory");
    const expectedOverlap=["same","below","above"].includes(fault) && msg.includes("must be disjoint");
    if(!(e instanceof Fault) && !cleanup && !expectedDirectory && !expectedOverlap && !msg.includes("returned null process/thread handles"))throw e;
  }
  if(box && publishedToken===undefined)assert.throws(()=>Box.prototype.spawn.call(box,{stdio:"inherit",command:cmd}),/not initialized/);
  const order=["mint","integrity","dacl","job","create","assign","resume","returned"];
  assert.deepEqual(sourceEvents,order.filter(key=>trace[key]!==undefined));
  const ptr=x=>String(Number(x));
  const c=record([record([strings(cfg.writableDirs),opt(cfg.tempDir,q),q(cfg.mode),opt(cfg.writeSid,q),opt(cfg.tempWriteSid,q),cfg.manageDacls]),q(cmd),strings(args),pipe]);
  const h=record([fault!=="before",parent,logon,world,low,'(fun s => if s == '+q(workSid)+' then '+workspace+' else '+temp+')',
    Number(fault!=="create-token"),opt(fault==="null-token"?null:restricted,ptr),fault!=="low-prepare",
    fault!=="low-set",fault!=="dacl-prepare",fault!=="dacl-set",fault!=="close-parent"]);
  const j=record([q(cwd),opt(fault==="job"?null:job,ptr),fault!=="limit",!["stdio","inherit"].includes(fault),
    Number(fault!=="create-process"),fault!=="decode",opt(fault==="null-process"?null:proc,ptr),
    opt(fault==="null-thread"?null:thread,ptr),pid,fault!=="assign",fault==="resume"?4294967295:1]);
  const C=id+"C",H=id+"H",J=id+"J",base=id+"Base";
  const forward=relation(root,dir), back=relation(dir,root);
  const rel="(fun a b => if a == "+q(root)+" && b == "+q(dir)+" then "+opt(forward,q)+
    " else if a == "+q(dir)+" && b == "+q(root)+" then "+opt(back,q)+" else none)";
  const abs=[forward,back].filter(x=>x!==undefined && path.win32.isAbsolute(x));
  const geo=record(["id","fun p => (p != "+q(root)+" || "+isDir(root)+") && (p != "+q(dir)+" || "+isDir(dir)+")",rel,
    abs.length?"fun p => "+abs.map(x=>"p == "+q(x)).join(" || "):"fun _ => false"]);
  lean.push("private def "+C+" : WindowsRunner.Child := "+c,"private def "+id+"G : Geometry := "+geo,
    "private def "+base+" : TokenHost := "+h,"private def "+H+" : TokenHost := withPaths "+id+"G "+base+" "+C+".config",
    "private def "+J+" : JobHost := "+j);
  const initTerm=n=>n+" "+H+" "+C+".config";
  const jobTerm=n=>n+" "+H+" "+J+" "+C;
  guard(initTerm("mint"),opt(trace.mint,x=>record([x[0],x[1],list(x[2])])));
  guard(initTerm("integrity"),opt(trace.integrity,pair));guard(initTerm("defaultDacl"),opt(trace.dacl,pair));
  guard(initTerm("published"),opt(publishedToken,ptr));
  guard(jobTerm("jobLimit"),opt(trace.job,pair));
  guard(jobTerm("create"),opt(trace.create,x=>record([x[0],q(x[1]),q(x[2]),x[3]])));
  guard(jobTerm("assign"),opt(trace.assign,record));guard(jobTerm("resume"),opt(trace.resume==null?null:trace.assign,record));
  guard(jobTerm("returnedPid"),opt(trace.returned));
  const runnerHost=record(["fun _ => true","fun _ _ => true","true","fun _ => some "+q(dir),
    "(published "+H+" "+C+".config).isSome",true,true,pipe]);
  const admitted="(WindowsRunner.run ("+runnerHost+" : WindowsRunner.Host) digest "+strings(raw)+")";
  guard(admitted+".bind (create "+H+" "+J+")",opt(trace.create,x=>record([x[0],q(x[1]),q(x[2]),x[3]])));
  guard(admitted+".bind (returnedPid "+H+" "+J+")",opt(trace.returned));
  const through=name=>"throughRunner "+name+" ("+runnerHost+" : WindowsRunner.Host) "+id+"G "+base+" "+J+" digest "+strings(raw);
  guard(through("create"),opt(trace.create,x=>record([x[0],q(x[1]),q(x[2]),x[3]])));
  guard(through("returnedPid"),opt(trace.returned));
}
async function main(){
  const faults=["ok","same","above","below","realpath","missing-root","missing-temp","before","create-token","null-token","low-prepare","low-set","dacl-prepare","dacl-set",
    "close-parent","job","limit","stdio","inherit","create-process","decode","null-process","null-thread","assign","resume"];
  for(const mode of ["read-only","managed","runner-owned"])
    for(const [i,f] of faults.entries())await compare(mode,f,i);
  await compare("managed","ok",1);
  lean.splice(2,0,"private def digest (b : ByteArray) : ByteArray :=",
    ...Array.from(messages,([k,v])=>"  if b == "+k+" then "+v+" else"),"  ByteArray.empty");
  fs.writeFileSync(path.join(out,"WindowsNativeObservations.lean"),lean.join("\n")+"\n");
  console.log("Windows native token and suspended launch:",checks,"observations across",serial,"offline calls");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
