// Run the pinned provider methods with real Node hashing and in-memory native grants.
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const [compiler,dsh,out] = process.argv.slice(2);
require("./extract-windows-grant.cjs")(compiler,dsh,out);
const {file,methods,declarations,load} = require("./source-fixture.cjs")(compiler,dsh);
const sidSource = file("sandbox/sandbox-windows-acl/src/workspace-sid.ts");
const body = declarations(sidSource,["workspaceWriteSid","tempWriteSid"]);
const sids = hash => load(body,"({workspaceWriteSid,tempWriteSid})",{createHash:hash});
const real = sids(createHash);
const provider = file("sandbox/sandbox-local/src/index.ts");
const q = JSON.stringify;
const bytes = data => "(ByteArray.mk #["+Array.from(data).join(",")+"])";
const list = xs => "["+xs.join(",")+"]";
const option = (x,fmt) => x === undefined ? "none" : "(some "+fmt(x)+")";
const cap = x => "⟨"+q(x.dir)+","+q(x.writeSid)+"⟩";
const hashFacts = new Map();
const lines = [];
const deliveries = [];
let checks = 0, serial = 0;
function guard(term,value) { lines.push("#guard ("+term+") == "+value); checks++; }
function remember(value,temp=false) {
  const msg = Buffer.from((temp?"temp\0":"")+value,"utf8");
  hashFacts.set(bytes(msg),bytes(createHash("sha256").update(msg).digest()));
}
for (const input of ["","C:\\work","C:\\space dir\\é","e\u0301","窗🚀","quote\"\\end"]) {
  for (const temp of [false,true]) {
    remember(input,temp);
    guard((temp?"temporary":"workspace")+" digest "+q(input),q((temp?real.tempWriteSid:real.workspaceWriteSid)(input)));
  }
}
for (const [a,b] of [[0,0],[1,2],[1073741822,1073741823],[1073741824,2147483647],
    [4294967295,4294967294],[0x01020304,0xa0b0c0d0]]) {
  const data = Buffer.alloc(32);
  data.writeUInt32LE(a,0); data.writeUInt32LE(b,4);
  const constant = sids(()=>({update(){return this;},digest(){return data;}}));
  guard("format WindowsGrantData.workText "+bytes(data),q(constant.workspaceWriteSid("fixed")));
  guard("format WindowsGrantData.tempText "+bytes(data),q(constant.tempWriteSid("fixed")));
}
class Fault extends Error {}
const common = {session:"S",root:"C:\\Work",outside:true,workCreate:true,workAdd:true,tempCreate:true,tempAdd:true};
function sequence(cases) {
  let c,cleanup,createCalls,workspaceNew;
  const Provider = methods(provider,["materializeAclGrant","windowsAclRunnerArgv"],{
    ...real,tmpdir:()=>"C:\\Temp",join:path.win32.join,
    mkdtempSync(prefix) {
      assert.equal(prefix,"C:\\Temp\\dsh-");
      if(!c.newDir)throw new Fault();
      return c.newDir;
    },
    isTempRootInsideWorkspace(root,temp) {
      assert.equal(root,c.root);assert.equal(temp,"C:\\Temp");
      if(c.outsideError)throw new Fault();
      return !c.outside;
    },
    AclWriteGrant:{create(sid) {
      const work = workspaceNew && createCalls++ === 0;
      assert.equal(sid,work?real.workspaceWriteSid(c.root):real.tempWriteSid(c.newDir));
      if(!(work?c.workCreate:c.tempCreate))throw new Fault();
      return {add(dir,standing){
        assert.equal(dir,work?c.root:c.newDir);assert.equal(standing,work?true:undefined);
        if(!(work?c.workAdd:c.tempAdd))throw new Fault();
      },dispose(){cleanup.push("dispose");if(c.cleanupFault)throw new Fault();}};
    }},
    aclPreparationFailure:(_,cause,secondary=[])=>{
      assert.ok(cause instanceof Fault);assert.ok(secondary.every(e=>e instanceof Fault));return new Fault();
    },
    SandboxPreparationError:Fault
  });
  const runner = Object.assign(new Provider(),{workspaceGrants:new Map(),tempCapabilities:new Map(),
    windowsAclRunnerInvocation:()=>["node","runner"],removeTempDir(dir){
      assert.equal(dir,c.newDir);cleanup.push("remove");if(c.cleanupFault)throw new Fault();
    }});
  let prior = "({} : Cache)";
  for (const opts of cases) {
    const id="grant"+serial++;
    c={...common,newDir:"C:\\Temp\\dsh-"+id,...opts};
    remember(c.root); if(c.newDir)remember(c.newDir,true);
    cleanup=[];createCalls=0;workspaceNew=!runner.workspaceGrants.has(c.root);
    const key=JSON.stringify([c.session,c.root]);
    const old=runner.tempCapabilities.get(key);
    let argv;
    try {argv=runner.windowsAclRunnerArgv({sessionId:c.session,workspaceRoot:c.root,mode:"workspace-write"});}
    catch(e){if(!(e instanceof Fault))throw e;}
    if(c.expectedCleanup)assert.deepEqual(cleanup,argv?[]:c.expectedCleanup);
    if(argv)deliveries.push(argv.slice(2));
    const got=argv && runner.tempCapabilities.get(key);
    if(old && got)assert.equal(got,old);
    const args=[q(c.session),q(c.root),c.outside&&!c.outsideError,c.workCreate,c.workAdd,option(c.newDir,q),c.tempCreate,c.tempAdd];
    lines.push("private def "+id+"C : Call := ⟨"+args.join(",")+"⟩");
    lines.push("private def "+id+" := materialize digest "+id+"C "+prior);
    guard(id+".value",option(got,cap));
    guard(id+".cache.workspaces",list(Array.from(runner.workspaceGrants.keys()).reverse().map(q)));
    const entries=Array.from(runner.tempCapabilities).reverse().map(([k,v])=>{
      const [session,root]=JSON.parse(k);
      return "(("+q(session)+","+q(root)+"),"+cap(v)+")";
    });
    guard(id+".cache.temps",list(entries));
    const plan="("+id+".value.map fun v => [\"node\",\"runner\"] ++ ShellProfileData.winGrant "+
      q(c.root)+" v.dir \"workspace-write\" (workspace digest "+q(c.root)+") v.sid)";
    guard(plan,option(argv,x=>list(x.map(q))));
    prior=id+".cache";
  }
}
sequence([{}, {newDir:undefined,tempCreate:false}, {outside:false}, {outsideError:true},
  {session:"T"}, {root:"C:\\Other"}, {root:"C:\\Other",session:"T"}, {},
  {session:'S","T',root:"C:\\Work"}, {session:"S",root:'T","C:\\Work'}, {session:"🚀",root:"C:\\窗"}]);
for (const bad of [{outside:false},{outsideError:true},{workCreate:false},
    {workAdd:false,expectedCleanup:["dispose"]},{newDir:undefined},
    {tempCreate:false,expectedCleanup:["remove"]},{tempAdd:false,expectedCleanup:["dispose","remove"]},
    {tempAdd:false,cleanupFault:true,expectedCleanup:["dispose","remove"]}]) {
  sequence([bad,bad,{}, {...bad,session:"T"}, {}, {session:"T"}]);
}
async function finish() {
  require("./extract-windows-runner.cjs")(compiler,dsh,out);
  const runnerCalls=await require("./windows-runner-fixture.cjs")(compiler,dsh,deliveries,real,remember,guard);
  const definitions = ["import WindowsRunner","open HarnessSecurity HarnessSecurity.WindowsGrant",
    "private def digest (msg : ByteArray) : ByteArray :=",
    ...Array.from(hashFacts,([k,v])=>"  if msg == "+k+" then "+v+" else"),"  ByteArray.empty"];
  fs.writeFileSync(path.join(out,"WindowsGrantObservations.lean"),definitions.concat(lines,"").join("\n"));
  console.log("Windows grant and SID observations:",checks,"including",serial,"stateful profile calls and",runnerCalls,"runner calls");
}
finish().catch(error=>{console.error(error);process.exitCode=1;});
