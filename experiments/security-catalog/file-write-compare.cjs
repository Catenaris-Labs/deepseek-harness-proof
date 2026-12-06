// Run the source write tool, sandbox, local writer and atomic publication with
// in-memory host reads and syscalls. Compare attempted destinations, including
// attempts that throw, and assert object identity at the intermediate transfers.
const assert = require("node:assert/strict");
const path = require("node:path").posix;
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {literal,oracle} = require("./oracle.cjs");
const tree = file("fs/fs-local/src/index.ts");
const backend = file("fs/fs-sandbox/src/index.ts");
const fsio = file("fs/fs-local/src/fsio.ts");
const rootTree = file("sandbox/sandbox/src/roots.ts");
const tool = file("fs/tool-fs/src/write.ts");
const defs = ["open FileWrite Escalation"];
const successes = oracle(out,"ApprovedWriteObservations","ApprovedWrite",defs);
const checks = oracle(out,"FileWriteObservations","FileWrite",defs);
class Refusal extends Error {}
const escalation=require("./escalation-service-fixture.cjs")(compiler,dsh);
const denied = () => {throw new Refusal()};
const target = {displayPath:"/display/item",targetKey:"/first/item"};
const fresh = {displayPath:"/display/item",targetKey:"/fresh/item"};
const extra = "/extra", workspace = "/work", temp = "/user-temp";
const code = (tree,names) => names.map(name=>decl(tree,name).getText()).join("\n");
const body = only(tool,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="execute");
const families = ["unconditional","create","replace"];
const states = ["missing","file","other"];
const cwdSource=file("fs/tool-fs/src/session-cwd.ts");
const sessionResolveOptions=load(declarations(cwdSource,["sessionResolveOptions"]),"sessionResolveOptions");
const mutation = load(declarations(tool,["parseWriteArgs"])+"\nfunction make(ctx,sandbox){return {"+body.getText()+"}}","make",{
  ToolArgsError:Refusal, sessionResolveOptions,
  remediateFsError:e=>e, mutationResult:()=>true,
});
const classes = require("./fs-publication-fixture.cjs").localWriter({load,decl,tree,backend});
const makeAtomic = require("./fs-publication-fixture.cjs")({load,decl,fsio});
const rootsFactory = load("function make(env){const {realpathSync,statSync,relative,tmpdir,SandboxInvalidRootError}=env;"+
  code(rootTree,["canonicalPath","additionalRoot","workspaceWritableRoots","writableRoots"]).replace(/export function/g,"function")+
  ";return writableRoots}","make");
const containmentTree = file("fs/fs-sandbox/src/containment.ts");
const makePathCheck = load("function make(env){const {stat,dirname,sep,fsErrorFromErrno}=env;"+
  declarations(containmentTree,["MISSING_CODES","isMissing","comparablePath","isLexicallyUnder",
    "statIfPresent","sameIdentity","isPathUnder"]).replace(/export function/g,"function").replace(/export async function/g,"async function")+
  ";return isPathUnder}","make");
const parentTerm = '(fun p => if p = "/fresh/item" then "/fresh" else "/")';
function simulation(root,failure) {
  const read = p => {
    if(failure==="inspect" && p===extra)throw Object.assign(new Error(),{code:"EACCES"});
    if(p===fresh.targetKey)throw Object.assign(new Error(),{code:"ENOENT"});
    return {dev:1n,ino:p==="/"?90n:p==="/fresh"?71n:p===root?71n:12n};
  };
  return makePathCheck({stat:async(p,opts)=>{assert.deepEqual(opts,{bigint:true});return read(p)},
    dirname:path.dirname,sep:"/",fsErrorFromErrno:()=>new Refusal()});
}
function pathTerm(root,failure) {
  const rstat='(fun p => '+(failure==="inspect"?'if p = "/extra" then none else ':'')+
    'some (some (1,if p = '+literal(root)+' then 71 else 12)))';
  // Only /fresh/item, /fresh and / are visited by dirname in this fixture.
  const astat='(fun _ p => if p = "/fresh/item" then some none else some (some (1,if p = "/fresh" then 71 else 90)))';
  return '(⟨id,"/",'+parentTerm+','+rstat+','+astat+'⟩ : PathView)';
}

async function sample({mode,intent,state,version="v",platform="darwin",failure="",root=workspace,hasMode=true,desired,reply="allowed-once",filePath="fixture.txt",text="fixture-content"}) {
  const authority = {mode,workspaceRoot:workspace,additionalWritableRoots:[extra],sessionId:"session"};
  const requested = intent==="unconditional"?undefined:intent==="create"?{kind:"createIfAbsent"}:{kind:"replaceIfVersion",version:"v"};
  const existing = state==="missing"?null:{type:state==="file"?"file":"directory",version,mode:hasMode?384:undefined};
  let allowed,effective;
  const attempts=[],commits=[],rootsTried=[];
  const signal=new AbortController().signal;
  const exec={signal,agent:{session:{id:"session"}},callId:"call"};
  let stagedContent, lock, asked=0;
  const log=(op,p)=>attempts.push([op,p,stagedContent]);
  const replaceMissing = ["replaceMissing","fallbackFailed"].includes(failure);
  const publishCall = (op,p) => {
    log(op,p);
    if (op === "replace" && replaceMissing) throw Object.assign(new Refusal(),{code:"ENOENT"});
    if (failure === op+"Failed" || (op === "rename" && failure === "fallbackFailed")) denied();
    commits.push([op,p,stagedContent]);
  };
  const atomic=makeAtomic({
    dirname:path.dirname,join:path.join,basename:path.basename,randomUUID:()=>"id",mkdir:async()=>{},
    chmod:async()=>{},throwIfAborted:()=>{},copyFileDaclWin32:async()=>{},replaceFileWin32:async p=>publishCall("replace",p),
    link:async(_from,p)=>publishCall("link",p),rename:async(_from,p)=>publishCall("rename",p),lstat:denied,rm:async()=>{if(failure==="cleanup")denied()},
    throwGuardedCreateFailure:async e=>{throw e},
    open:async()=>({chmod:async()=>{},sync:async()=>{},close:async()=>{},writeFile:async(value,{signal:s})=>{
      assert.equal(s,signal);stagedContent=value;if(failure==="staging")denied();
    }}),
    isENOENT:e=>e.code==="ENOENT",isAbortError:()=>false,writeIoError:(_p,e)=>e,
    removeStagingDirOrThrow:async(_dir,e)=>{throw e},
  });
  const writableRoots=rootsFactory({realpathSync:{native:p=>{
    if(p===extra&&failure==="extra")denied();return p==="/tmp"?"/physical/tmp":p;
  }},statSync:()=>({isDirectory:()=>true}),relative:path.relative,tmpdir:()=>temp,SandboxInvalidRootError:Refusal});
  const checkPath=simulation(root,failure);
  const Sandbox=classes({probe:async p=>{assert.equal(p,allowed.targetKey);if(commits.length && failure==="afterProbe")denied();return existing},
    FsError:Refusal,writeFileAtomic:atomic,readTextForDiff:async()=>null,normalizeLineEndings:x=>x,
    writableRoots,isPathUnder:async(k,r)=>{assert.equal(k,fresh.targetKey);rootsTried.push(r);
      return checkPath(k,r,true);}});
  const fs=new Sandbox();
  fs.config={diffBasisMaxBytes:4};fs.internals={platform};
  fs.versionAfterWrite=()=>"";fs.locks=new Map();
  const withLock=fs.withLock.bind(fs);
  fs.withLock=(k,f)=>{lock=k;return withLock(k,f)};
  fs.resolve=async(p,options)=>{
    if(options){assert.equal(options.cwd,workspace);assert.equal(options.signal,signal);assert.equal(p,filePath);return target}
    assert.equal(p,target.displayPath);if(failure==="resolve")denied();return fresh;
  };
  const ctx={fs,workingDirectory:{ensure:async(agent,s)=>{
    assert.equal(agent,exec.agent);assert.equal(s,signal);return workspace;
  }},waterfall:async(event,t,e)=>{assert.equal(event,"fs/write-intent");
    assert.equal(t,target);assert.equal(e,exec);return requested;}};
  const sandbox=new escalation.File();
  sandbox.escalationModes=["workspace-write","danger-full-access"];
  sandbox.mapError=e=>e;
  sandbox.policy={resolve:({session})=>{
    assert.equal(session,exec.agent.session);asked++;
    if(failure==="policy")denied();
    return authority;
  }};
  sandbox.ctx={get:name=>{
    assert.equal(name,"approval");
    return {request:q=>{
      assert.equal(q.toolName,"write");assert.equal(q.callId,exec.callId);
      assert.equal(q.agent,exec.agent);assert.equal(q.signal,signal);
      assert.equal(q.reason,"escalate sandbox to "+desired+": fixture reason");
      return reply;
    }};
  }};
  const realResolve=sandbox.resolvePolicy.bind(sandbox);
  sandbox.resolvePolicy=async(...args)=>{
    const policy=await realResolve(...args);
    effective=policy.mode;allowed=effective==="danger-full-access"?target:fresh;
    return policy;
  };
  let finished=false;
  try {await mutation(ctx,sandbox).execute({file_path:filePath,content:text,
    ...(desired===undefined?{}:{sandbox_permissions:desired,justification:"fixture reason"})},exec);finished=true}
  catch(e){if(!(e instanceof Refusal || e instanceof escalation.Refusal))throw e;}
  assert.equal(asked,1);
  assert.equal(fs.locks.size,0);
  if(failure==="afterProbe" || failure==="cleanup"){
    assert.equal(commits.length,1);
    assert.equal(finished,failure==="cleanup");
  }
  if(attempts.length)assert.equal(lock,allowed.targetKey);
  const p='(⟨'+literal(mode)+',"/work",some ["/extra"],some "session"⟩ : Policy)';
  const host='(⟨(fun _ => '+(failure==="resolve"?'none':'some ⟨"/display/item","/fresh/item"⟩')+'),'+
    '(fun x => if x = "/tmp" then "/physical/tmp" else x),'+
    '(fun x => '+(failure==="extra"?'none':'some x')+'),"/user-temp",'+
    'containsPath '+pathTerm(root,failure)+' 3⟩ : Host)';
  const s=state==="file"?'(.file '+literal(version)+')':'.'+state;
  const i=intent==="replace"?'(.replace "v")':'.'+intent;
  const v='(⟨fun _ => some '+s+', fun _ => '+(failure!=="staging")+', '+hasMode+', '+literal(platform)+', '+replaceMissing+'⟩ : IOView)';
  const escalationArgs=desired===undefined?'⟨none,none,false⟩':'⟨some '+literal(desired)+',some "fixture reason",false⟩';
  const decision='⟨true,"ask",false,false,false,'+literal(reply)+',true⟩';
  const resolved='(fromHistory .file '+p+' ⟨some 1,"write","call"⟩ '+escalationArgs+' '+decision+' []).output';
  const inputs=host+' '+(failure==="policy"?'none':resolved)+' ⟨"/display/item","/first/item"⟩ '+i+' '+v;
  const result='publish '+inputs+' '+literal(text);
  const expected='(['+attempts.map(([o,k,c])=>'⟨.'+o+','+literal(k)+','+literal(c)+'⟩').join(',')+'] : List Attempt)';
  checks.observe('('+result+' == '+expected+')',true);
  const replies='⟨'+(failure!=="linkFailed")+',.'+(replaceMissing?'missing':failure==="replaceFailed"?'failed':'ok')+
    ','+(!["renameFailed","fallbackFailed"].includes(failure))+'⟩';
  const published='(['+commits.map(([o,k,c])=>'⟨.'+o+','+literal(k)+','+literal(c)+'⟩').join(',')+'] : List Attempt)';
  const entry='⟨1,⟨"agent","signal","write","call",7,⟨'+literal(filePath)+','+literal(text)+'⟩⟩⟩';
  const resolver='(fun p => if p = '+literal(filePath)+' then some ⟨"/display/item","/first/item"⟩ else none)';
  const run='⟨'+resolver+','+host+','+(failure==="policy"?'none':resolved)+','+i+','+v+','+replies+'⟩';
  successes.observe('(ApprovedWrite.writes '+entry+' '+run+' == '+published+')',true);
  if(effective==="workspace-write" && !["policy","resolve","extra"].includes(failure)){
    const ordered=[workspace,extra,"/physical/tmp",temp], stop=ordered.findIndex(r=>r===root||(r===extra&&failure==="inspect"));
    assert.deepEqual(rootsTried,stop<0?ordered:ordered.slice(0,stop+1));
  }
}
async function pathCases(){
  const examples=[
    [path,"/root/a","/root",true],[path,"/root","/root",true],
    [path,"/root/a","/root/",true],[path,"/root2/a","/root",true],
    [path,"/Root/a","/root",true],[path,"/Root/a","/root",false],
    [require("node:path").win32,"C:\\Root\\a","c:\\root",false],
    [require("node:path").win32,"C:\\root2\\a","C:\\root",false],
  ];
  for(const [dialect,item,base,sensitive] of examples){
    const parent=dialect.dirname(item);
    const seen=[];
    for(let p=item;;p=dialect.dirname(p)){
      seen.push(p);
      if(dialect.dirname(p)===p)break;
    }
    for(const scenario of ["absent","identical","sameDevice","missingRoot","statError"]){
      const stat=p=>{
        if(scenario==="statError")throw Object.assign(new Error(),{code:"EACCES"});
        if(p===base&&scenario!=="missingRoot")return {dev:2n,ino:9n};
        if(p===parent&&scenario==="identical")return {dev:2n,ino:9n};
        if(p===parent&&scenario==="sameDevice")return {dev:2n,ino:8n};
        throw Object.assign(new Error(),{code:"ENOENT"});
      };
      const source=makePathCheck({stat:async p=>stat(p),dirname:dialect.dirname,sep:dialect.sep,fsErrorFromErrno:()=>new Refusal()});
      function statTerm(p){
        try {const {dev,ino}=stat(p);return 'some (some ('+dev+','+ino+'))'}
        catch(e){return e.code==="ENOENT"?'some none':'none'}
      }
      function mapping(keys,f,fallback){
        return '(fun p => '+keys.map(k=>'if p = '+literal(k)+' then '+f(k)+' else ').join('')+fallback+')';
      }
      const spell=sensitive?'id':mapping([...new Set([item,base])],k=>literal(k.toLowerCase()),'p');
      const view='(⟨'+spell+','+literal(dialect.sep)+','+mapping(seen,k=>literal(dialect.dirname(k)),'p')+
        ',(fun _ => '+statTerm(base)+'),(fun _ => '+mapping(seen,statTerm,'some none')+')⟩ : PathView)';
      let observed;
      try {observed='some '+await source(item,base,sensitive)}
      catch(e){if(!(e instanceof Refusal))throw e;observed='none'}
      checks.observe('(containsPath '+view+' '+seen.length+' '+literal(item)+' '+literal(base)+' == '+observed+')',true);
    }
  }
}
(async()=>{
  await pathCases();
  for(const mode of ["read-only","workspace-write","danger-full-access"]){
    for(const intent of families) for(const state of states) for(const platform of ["linux","win32"])
      await sample({mode,intent,state,platform});
  }
  for(const root of [workspace,extra,"/physical/tmp",temp,"/no-grant"])
    for(const failure of ["","resolve","inspect","extra","policy","staging"])
      await sample({mode:"workspace-write",state:"missing",intent:"create",root,failure});
  for(const mode of ["workspace-write","danger-full-access"])
    for(const version of ["v","old"]) for(const hasMode of [true,false])
      await sample({mode,version,intent:"replace",state:"file",platform:"win32",failure:"replaceMissing",hasMode});
  for(const desired of ["workspace-write","danger-full-access"])
    for(const reply of ["allowed-once","rejected","cancelled","unavailable"])
      await sample({mode:"read-only",intent:"create",state:"missing",desired,reply});
  for(const [intent,state,platform,failure] of [
    ["create","missing","linux","linkFailed"],["unconditional","missing","linux","renameFailed"],
    ["replace","file","win32","replaceFailed"],["replace","file","win32","fallbackFailed"],
    ["replace","file","win32","afterProbe"],["replace","file","win32","cleanup"],
  ]) await sample({mode:"workspace-write",intent,state,platform,failure});
  await sample({mode:"workspace-write",intent:"create",state:"missing",filePath:" 带空格 ",text:""});
  await sample({mode:"danger-full-access",intent:"unconditional",state:"file",filePath:"sub/second.txt",text:"正文🙂"});
  console.log("File write attempt and containment observations:",checks.write());
  console.log("Successful destination publication observations:",successes.write());
})().catch(e=>{console.error(e);process.exitCode=1});
