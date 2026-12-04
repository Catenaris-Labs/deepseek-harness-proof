// Mutations run entirely in memory. The source supplies the sandbox, local
// file guards, matchers, writeFileAtomic, removeFile, and the registered edit body.
const assert = require("node:assert/strict");
const path = require("node:path").posix;
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle} = require("./oracle.cjs");
const fsio = file("fs/fs-local/src/fsio.ts");
const edit = file("fs/tool-fs/src/edit.ts");
const local = file("fs/fs-local/src/index.ts");
const sandbox = file("fs/fs-sandbox/src/index.ts");
const makeAtomic = require("./fs-publication-fixture.cjs")({load,decl,fsio});
const escalation = require("./escalation-service-fixture.cjs")(compiler,dsh);
class FsError extends Error {constructor(message,code){super(message);this.code=code}}
const fail = () => { throw new FsError("fixture","FS_IO_ERROR"); };
const actual = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
const {restoreLineEndings,applyLiteralEdit,removeFile}=actual(fsio,["restoreLineEndings","applyLiteralEdit","countOccurrences",
  "normalizeLineEndings","removeFile"],{FsError,isPermissionError:()=>false,errorMessage:e=>e.message});
const {applyHunks}=actual(file("fs/fs-patch/src/apply.ts"),["WHITE_SPACE","trimWhitespace","normalizePunctuation",
  "MATCH_PASSES","seekSequence","applyHunks"]);
const {sessionResolveOptions}=actual(file("fs/tool-fs/src/session-cwd.ts"),["sessionResolveOptions"]);
const body=only(edit,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="execute");
const record=file("deliverables/workspace-changes/src/index.ts");
const listener=only(record,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0]?.text==="fs/edit-intent");
const makeCapture=load("function build(capture){return "+listener.arguments[1].getText()+"}","build");
const plugin=file("fs/tool-fs/src/index.ts");
const configs=JSON.parse(require("node:fs").readFileSync(require("node:path").join(out,"file-mutation-presets.json"),"utf8"));
const configDecl=only(plugin,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="Config");
const scalar=()=>({default:x=>x});
const defaultConfig=load("const Config="+configDecl.initializer.getText(),"Config",{
  z:{boolean:scalar,number:scalar,object:x=>x},READ_LIMIT:2000,STREAM_MIN_SIZE:1024,
  READ_MAX_BYTES:1024,READ_MAX_LINE_LENGTH:100,
});
const install=actual(plugin,["assertPositiveInteger","apply"],{
  applyReadTool:()=>{},applyReadImageTool:()=>{},applyWriteTool:()=>{},
  applyApplyPatchTool:()=>{throw Error("unexpected stock patch tool")},
  applyEditTool:ctx=>{ctx.hasEdit=true},FsSandboxController:class{},
}).apply;
const registered=new Set();
for(const [name,config] of Object.entries(configs)){
  const ctx={inject:()=>{}};
  install(ctx,{...defaultConfig,...config});
  if(ctx.hasEdit)registered.add(name);
}
const makeEdit=load(declarations(edit,["parseEditArgs"])+"\nfunction make(ctx,sandbox){return {"+body.getText()+"}}","make",
  {ToolArgsError:FsError,sessionResolveOptions,remediateFsError:e=>e,mutationResult:()=>true});
const methods=(tree,names)=>names.map(n=>decl(tree,n).getText()).join("\n");
const operations=["editText","patchText","deleteFile","moveFile"];
const makeProvider=load("function make(env){const {probe,readForEdit,readTextForDiff,applyLiteralEdit,applyHunks,"+
  "restoreLineEndings,writeFileAtomic,removeFile,FsError,writableRoots,isPathUnder}=env;class Local{"+
  methods(local,[...operations,"withLock","withLocks","requireFile","writeTarget","patchContent"])+"}\nclass Sandbox extends Local{"+
  methods(sandbox,["checkedTarget",...operations])+"}return Sandbox}","make");
const defs=["open FileWrite FileMutation Escalation","private def rawSrc : Target := ⟨\"/src\",\"/raw/a\"⟩",
  "private def rawDst : Target := ⟨\"/dst\",\"/raw/b\"⟩"];
const checks=oracle(out,"FileMutationObservations","FileMutation",defs);
const str=JSON.stringify;
const constructors={missing:".missing",file:'(.file "v")',other:".other"};
const intents={plain:".unconditional",create:".create",replace:'(.replace "v")',stale:'(.replace "old")'};
const versionTerm=v=>v===undefined?"none":"(some "+str(v)+")";
const rawSrc={displayPath:"/src",targetKey:"/raw/a"},rawDst={displayPath:"/dst",targetKey:"/raw/b"};
let count=0;
async function trial(kind,options={}){
  const {mode="workspace-write",source="file",dest="missing",version,destination="plain",fault="",
    srcAllowed=true,dstAllowed=true,same=false,platform="linux",hasMode=true,all=false,
    original="old\n",oldText="old",newText="new",crlf=false,hasPatch=false,patchMatches=true,
    desired,reply="allowed-once",preset="standard"}=options;
  const agent={session:{}}, controller=new AbortController(), exec={agent,callId:"slot",signal:controller.signal};
  const actor={mode,workspaceRoot:"/work",sessionId:"session"};
  const actualMode=desired===undefined?mode:desired;
  const freshSrc={displayPath:"/src",targetKey:"/fresh/a"};
  const freshDst={displayPath:"/dst",targetKey:same?freshSrc.targetKey:"/fresh/b"};
  const s=actualMode==="danger-full-access"?rawSrc:freshSrc, d=actualMode==="danger-full-access"?rawDst:freshDst;
  const asInfo=t=>t==="missing"?null:{type:t==="file"?"file":"directory",version:"v",mode:hasMode?384:undefined};
  const expected=version===undefined?undefined:{version};
  const expectedDestination=destination==="plain"?undefined:destination==="create"?{kind:"createIfAbsent"}:
    {kind:"replaceIfVersion",version:destination==="replace"?"v":"old"};
  const hunks=[{lineNumber:1,oldLines:[patchMatches?"old":"absent"],newLines:["patched"],isEndOfFile:false}];
  const patched=applyHunks(original,hunks);
  let stagedText, putReturned=false, checksStarted=0;
  const trace=[];
  const syscall=(op,key)=>{trace.push(["put",op,key,stagedText]);if(fault==="publish")fail()};
  const writeFileAtomic=makeAtomic({throwIfAborted:s=>{if(s?.aborted)fail()},dirname:path.dirname,
    basename:path.basename,join:path.join,randomUUID:()=>"fixed",mkdir:async()=>{},chmod:async()=>{},
    open:async()=>({chmod:async()=>{},close:async()=>{},sync:async()=>{},writeFile:async(value)=>{
      stagedText=value;if(fault==="stage")fail();
    }}),copyFileDaclWin32:async()=>{},replaceFileWin32:async(key)=>{
      syscall("replace",key);if(fault==="fallback")throw Object.assign(new Error(),{code:"ENOENT"});
    },link:async(_tmp,key)=>syscall("link",key),rename:async(_tmp,key)=>syscall("rename",key),
    rm:async()=>{},isENOENT:e=>e.code==="ENOENT",isAbortError:()=>false,writeIoError:(_p,e)=>e,
    removeStagingDirOrThrow:async(_p,e)=>{throw e},lstat:async()=>({isDirectory:()=>false}),
  });
  const Provider=makeProvider({probe:async key=>{
    if(putReturned && fault==="readback")fail();
    return asInfo(key===s.targetKey?source:dest);
  },readForEdit:async key=>{assert.equal(key,s.targetKey);if(fault==="read")fail();
    return {content:original,lineEndings:crlf?"CRLF":"LF"}},
    readTextForDiff:async()=>null,applyLiteralEdit,restoreLineEndings,applyHunks,removeFile,FsError,
    writeFileAtomic:async(...args)=>{
      assert.equal(args[3],kind==="move"?undefined:controller.signal);
      if(fault==="lateCancel")controller.abort();
      await writeFileAtomic(...args);putReturned=true;
    },writableRoots:()=>["/work"],isPathUnder:async(k,root)=>{assert.equal(root,"/work");
      return checksStarted===1?srcAllowed:dstAllowed;}});
  const fs=new Provider();fs.config={diffBasisMaxBytes:0};
  fs.internals={platform,removeFile:async key=>{trace.push(["remove",key]);if(fault==="remove")fail()},
    inspectBeforeMutation:async()=>{if(fault==="cancel")controller.abort()}};
  fs.resolve=async(p,opts)=>{
    if(opts){assert.equal(p,"relative");assert.equal(opts.cwd,"/work");return rawSrc}
    checksStarted++;assert.ok(p==="/src"||p==="/dst");return p==="/src"?freshSrc:freshDst;
  };
  const enterLocks=fs.withLocks.bind(fs);
  fs.locks=new Map();
  fs.withLocks=async(keys,next)=>{
    assert.deepEqual(keys,kind==="move"?[s.targetKey,d.targetKey]:[s.targetKey]);
    return enterLocks(keys,next);
  };
  fs.versionAfterWrite=()=>"after";
  const policy= new escalation.File();
  policy.escalationModes=["workspace-write","danger-full-access"];
  policy.mapError=e=>e;policy.policy={resolve:({session})=>{assert.equal(session,agent.session);return actor}};
  policy.ctx={get:()=>({request:q=>{assert.equal(q.agent,agent);assert.equal(q.callId,exec.callId);
    assert.equal(q.toolName,"edit");return reply;}})};
  const ctx={fs,workingDirectory:{ensure:async(a,sig)=>{assert.equal(a,agent);assert.equal(sig,exec.signal);return "/work"}},
    waterfall:async(tag,t,e)=>{assert.equal(tag,"fs/edit-intent");assert.equal(t,rawSrc);assert.equal(e,exec);
      return makeCapture(async(selected,actor)=>{assert.equal(selected,rawSrc);assert.equal(actor,exec);if(fault==="capture")fail()})(t,e,async()=>expected)}};
  let status="failed";
  try{
    if(kind==="edit"&&!registered.has(preset))fail();
    if(kind==="edit")await makeEdit(ctx,policy).execute({file_path:"relative",old_string:oldText,new_string:newText,
      replace_all:all,...desired?{sandbox_permissions:desired,justification:"fixture"}:{}},exec);
    if(kind==="patch")await fs.patchText(rawSrc,hunks,expected,exec.signal,actor);
    if(kind==="delete")await fs.deleteFile(rawSrc,expected,exec.signal,actor);
    if(kind==="move"){
      const result=await fs.moveFile(rawSrc,rawDst,{expectedSource:expected,expectedDestination,...hasPatch?{hunks}:{}},exec.signal,actor);
      assert.equal(result.destination.operation,dest==="missing"?"create":"update");
      if(!result.sourceDeleted)assert.equal(result.sourceFailure.code,"FS_IO_ERROR");
      status=result.sourceDeleted?"returned":"sourceRemovalFailed";
    }else status="returned";
  }catch(e){if(!(e instanceof FsError || e instanceof escalation.Refusal))throw e}
  assert.equal(fs.locks.size,0);
  const id="case"+count++;
  const pol='(⟨'+str(mode)+',"/work",none,some "session"⟩ : Policy)';
  const host=(fresh,allow)=>'(⟨fun p => some ⟨p,'+str(fresh.targetKey)+'⟩,id,some,"/tmp",fun _ _ => some '+allow+'⟩ : Host)';
  const srcH=host(freshSrc,srcAllowed),dstH=host(freshDst,dstAllowed);
  const view='(⟨fun k => some (if k = '+str(s.targetKey)+' then '+constructors[source]+' else '+constructors[dest]+'),'+
    '(fun _ => '+(fault==="read"?'none':'some ⟨'+str(original)+','+crlf+'⟩')+'),'+
    '(fun _ _ => '+versionTerm(patched.ok?patched.after:undefined)+'),'+(fault!=="cancel")+','+(fault!=="stage")+','+
    str(platform)+','+hasMode+','+(fault==="fallback")+','+(fault!=="publish")+','+(fault!=="readback")+','+(fault!=="remove")+',true⟩ : View)';
  const srcV=versionTerm(version);
  let term;
  if(kind==="move")term="move "+srcH+" "+dstH+" "+pol+" ⟨rawSrc,rawDst,"+srcV+","+intents[destination]+","+hasPatch+"⟩ "+view;
  else if(kind==="edit"){
    const args=desired?'⟨some '+str(desired)+',some "fixture",false⟩':'⟨none,none,false⟩';
    const request='⟨some 1,"slot","relative",⟨'+[str(oldText),str(newText),all].join(",")+'⟩,'+args+'⟩';
    const inputs='⟨fun agent path => if agent = some 1 ∧ path = "relative" then some rawSrc else none,'+
      ' fun agent target => if agent = some 1 ∧ target = rawSrc then '+(fault==="capture"?'none':'some ('+srcV+')')+' else none⟩';
    term='editCall '+str(preset)+' '+request+' '+inputs+' '+pol+' ⟨true,"ask",false,false,false,'+str(reply)+',true⟩ [] '+srcH+' '+view;
  }else term="single "+srcH+" "+pol+" rawSrc "+srcV+" "+view+" ."+kind;
  defs.push("private def "+id+" := "+term);
  const effects=trace.map(e=>e[0]==="remove"?".remove "+str(e[1]):".put ."+e[1]+" "+str(e[2])+" "+str(e[3]));
  checks.observe('('+id+' == (⟨['+effects.join(",")+'],.'+status+'⟩ : Trace))',true);
}
(async()=>{
  for(const k of ["edit","patch","delete","move"])for(const mode of ["workspace-write","read-only","danger-full-access"])
    for(const source of ["file","other","missing"])for(const version of [undefined,"v","old"])await trial(k,{mode,source,version});
  for(const k of ["edit","patch","delete","move"])for(const allow of [false,true])await trial(k,{srcAllowed:allow});
  for(const k of ["edit","patch","move"])for(const fault of ["read","stage","publish","readback"])await trial(k,{fault});
  for(const k of ["delete","move"])for(const fault of ["cancel","remove"])await trial(k,{fault});
  for(const dest of ["file","other","missing"])for(const destination of ["plain","create","replace","stale"])
    for(const platform of ["linux","win32"])await trial("move",{dest,destination,platform});
  for(const hasPatch of [true,false])for(const patchMatches of [true,false])for(const dstAllowed of [false,true])
    await trial("move",{hasPatch,patchMatches,dstAllowed});
  for(const k of ["edit","patch","move"])for(const hasMode of [true,false])
    await trial(k,{platform:"win32",dest:"file",fault:"fallback",hasMode,crlf:true});
  await trial("move",{same:true});
  await trial("move",{fault:"lateCancel"});
  for(const original of ["old old","not found","old\n","🪴old\nold"])for(const all of [true,false])
    await trial("edit",{all,original,newText:"next\r\nline",crlf:true});
  for(const desired of ["workspace-write","danger-full-access"])for(const reply of ["allowed-once","rejected","cancelled"])
    await trial("edit",{mode:"read-only",desired,reply});
  for(const preset of ["standard","cordis","ptc","minimal"])for(const fault of ["","capture"])
    await trial("edit",{preset,fault});
  console.log("File mutation source traces:",checks.write());
})().catch(e=>{console.error(e);process.exitCode=1});
