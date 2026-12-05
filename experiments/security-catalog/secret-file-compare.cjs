const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createRequire}=require("node:module");
const [compiler,root,out]=process.argv.slice(2);
require("./extract-secret-file.cjs")(compiler,root,out);
const {file,methods,declarations,load}=require("./source-fixture.cjs")(compiler,root);
const local=file("credentials/credentials-local/src/index.ts"), atomic=file("util/atomic-write/src/index.ts");
const read=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
const yamlReq=createRequire(path.join(root,"packages/credentials/credentials-local/package.json"));
const packagePath=process.env.DSH_YAML_ROOT||"yaml";
assert.equal(yamlReq(path.join(packagePath,"package.json")).version,"2.9.0");
const yaml=yamlReq(packagePath), io=fs.promises, q=JSON.stringify;
const brands=read(file("credentials/credentials/src/index.ts"),["REF_PATTERN","KEY_SEGMENT_PATTERN","credentialRef","isCredentialRefName","credentialKey","parseCredentialKey"],{brandString:v=>v});
const renderer=read(local,["DOCUMENT_VERSION","mutableDocument","deleteSectionEntry","renderRef","renderRecord","renderFlatLayoutMigration",
  "assertJsonValue","assertStorableApiKey"],{...yaml,...brands});
const parser=read(local,["DOCUMENT_VERSION","describeYamlError","parseCredentialsDocument","parseRefs","parseRecords","asSection",
  "parseRecord","assertFields","parseRecordEnv","assertJsonValue","sameJsonValue","isENOENT","GROUP_OTHER_BITS","assertOwnerOnly"],
  {...brands,...yaml,stat:io.stat,process,canonicalizeWatchPath:async p=>p});
const defs=["import SecretFile","open HarnessSecurity.SecretFile HarnessSecurity.SecretFileData"];
const list=xs=>"["+xs.join(",")+"]", opt=(x,f)=>x===undefined?"none":"(some "+f(x)+")";
let checked=0;
function guard(t,v){defs.push("#guard ("+t+") == "+v);checked++;}
const work=fs.mkdtempSync(path.resolve(out,"secret-file-"));
const error=code=>Object.assign(Error(code),{code});
async function scenario(index,site,o){
  const dir=path.join(work,String(index)), target=path.join(dir,"keys.yaml"), suffix="001122334455";
  await io.mkdir(dir,{mode:0o700});
  const key="provider/test", ref="DEMO", input=o.alternate?"a longer second fixture value":"synthetic-new";
  const existing=o.missing?{}:{[ref]:"synthetic-old"};
  const records=o.missing?{}:{[key]:{kind:"grant",payload:{state:"old"}}};
  const original=site==="migration"&&!o.noChange?"DEMO: synthetic-old\n":
    yaml.stringify({version:1,refs:existing,records,other:{note:"retain"}});
  await io.writeFile(target,original,{mode:0o600});
  const ops=[],history=[],replies=o.codes??[],expectedTemp=target+"."+suffix+".tmp";
  const label=p=>p===dir?"/d":p===target?"/d/keys.yaml":p===expectedTemp?"/d/keys.yaml."+suffix+".tmp":assert.fail("unexpected file");
  let reconciling=false;const reloadNotices=[];
  let render,attempt=0,commit=false,cleanOK=true,returned=false,notice;
  const fsHooks={
    dirname:path.dirname,process:{platform:o.win?"win32":"linux"},
    mkdir:async(p,opts)=>{ops.push(".mkdir "+q(label(p))+" "+opts.mode);assert.equal(opts.recursive,true);
      if(o.fail==="mkdir")throw error("mkdir");await io.mkdir(p,opts);},
    randomBytes:n=>{assert.equal(n,6);if(o.fail==="rng")throw error("rng");return Buffer.from(suffix,"hex");},
    writeFile:async(p,data,opts)=>{ops.push(".create "+q(label(p))+" "+q(data)+" "+opts.mode+" "+q(opts.flag));
      if(o.fail==="create"){await io.writeFile(p,data.slice(0,3),opts);throw error("create");}
      await io.writeFile(p,data,opts);
      if(process.platform!=="win32")assert.equal((await io.stat(p)).mode&0o077,0);},
    rename:async(p,d)=>{ops.push(".rename "+q(label(p))+" "+q(label(d)));
      const code=replies[attempt++];if(code)throw error(code);
      await io.rename(p,d);commit=true;history.push("rename");},
    rm:async(p,opts)=>{ops.push(".remove "+q(label(p)));assert.deepEqual(opts,{force:true});
      if(o.cleanupFail){cleanOK=false;throw error("cleanup");}await io.rm(p,opts);},
    setTimeout:(resolve,ms)=>{ops.push(".wait "+ms);resolve();}
  };
  const {writeFileAtomic}=read(atomic,["WINDOWS_TRANSIENT_RENAME_ERRORS","WINDOWS_RENAME_RETRY_INITIAL_MS",
    "WINDOWS_RENAME_RETRY_MAX_MS","WINDOWS_RENAME_RETRY_LIMIT","isTransientWindowsRenameError","renameAtomicTemp","writeFileAtomic"],fsHooks);
  const {withFileLock}=read(atomic,["DEFAULT_LOCK_WAIT_MS","LOCK_RETRY_INITIAL_MS","withFileLock"],{
    writeFile:io.writeFile,process,rm:async(p,opts)=>{assert.equal(p,target+".lock");assert.deepEqual(opts,{force:true});
      history.push("unlock");if(o.fail==="unlock")throw error("unlock");await io.rm(p,opts);}});
  const current={kind:"grant",payload:{text:input}};
  if(o.badRecord)current.payload={invalid:Infinity};
  const capture=(fn)=>(...xs)=>{const value=fn(...xs);render=value;return value;};
  const Local=methods(local,["enqueue","isClosed","set","unset","write","modifyRecord","deleteRecord","migrateFlatDocument","reconcileFromDisk","warnIgnoredKeys","changedRefs","changedRecords"],{
    ...parser,...brands,
    ...renderer,renderRef:capture(renderer.renderRef),renderRecord:capture(renderer.renderRecord),
    renderFlatLayoutMigration:capture(renderer.renderFlatLayoutMigration),DOCUMENT_LOCK_WAIT_MS:30000,
    dirname:path.dirname,mkdir:io.mkdir,readFile:io.readFile,withFileLock,writeFileAtomic});
  const note=kind=>{assert.equal(commit,true);history.push("notice");notice=kind;
    if(o.fail==="after")throw error("after");};
  const provider=Object.assign(new Local(),{spec:{filename:target},operations:Promise.resolve(),closed:!!o.closed,
    text:"previous cache",values:new Map(),records:new Map(),ctx:{logger:{warn(){},info:()=>note("migration")}},
    reconcileFromDisk:async()=>{if(o.fail==="read")throw error("read");reconciling=true;
      try{await Local.prototype.reconcileFromDisk.call(provider);}finally{reconciling=false;}},
    notifyUpdated:r=>{assert.equal(r,ref);if(reconciling)reloadNotices.push(r);else note("ref");},notifyRecordUpdated:k=>{assert.equal(k,key);if(reconciling)reloadNotices.push(k);else note(site);}});
  let edit;
  try{
    switch(site){
      case "ref": if(o.unset)await provider.unset(ref);else await provider.set(ref,input);break;
      case "record":await provider.modifyRecord(key,async record=>{if(o.missing)assert.equal(record,undefined);
        return o.noChange?undefined:current;});break;
      case "erase":await provider.deleteRecord(key);break;
      case "migration":await provider.migrateFlatDocument();break;
      default:assert.fail(site);
    }
    returned=true;
  }catch(e){assert.ok(o.fail || replies.length || o.badRecord || o.closed,String(e));}
  if(site==="ref")edit="(.ref "+!!o.unset+" "+!o.missing+")";
  if(site==="record")edit="(.record "+!o.noChange+" "+!o.badRecord+")";
  if(site==="erase")edit="(.erase "+!o.missing+")";
  if(site==="migration")edit="(.migration "+!o.noChange+")";
  if(site!=="migration"&&!o.missing&&!o.closed&&o.fail!=="read")assert.deepEqual(reloadNotices,[ref,key]);
  if(commit){
    const contents=await io.readFile(target,"utf8");assert.equal(contents,render);
    if(process.platform!=="win32")assert.equal((await io.stat(target)).mode & 0o777,0o600 & ~process.umask());
    const doc=yaml.parse(contents);
    if(site==="ref")assert.equal(doc.refs?.[ref],o.unset?undefined:input);
    if(site==="record")assert.deepEqual(doc.records[key],current);
    if(site==="erase")assert.equal(doc.records?.[key],undefined);
    if(site==="migration")assert.equal(doc.refs[ref],"synthetic-old");
    assert.deepEqual(history,["rename","notice","unlock"]);
  }else assert.equal(await io.readFile(target,"utf8"),original);
  const xs=list(replies.map(c=>opt(c,q)));
  const h="⟨"+[o.fail!=="mkdir",o.fail==="rng"?"none":"some ⟨[0,17,34,51,68,85],rfl⟩",o.fail!=="create",!!o.win,
    "(fun i => ("+xs+" : List (Option String))[i]?.join)",cleanOK].join(",")+"⟩";
  // A sentinel lets a mistaken no-op predicate reach the modeled writer and disagree.
  const ctx="⟨"+[!o.closed&&o.fail!=="read",opt(render??"unused rendered candidate",q),o.fail!=="after",o.fail!=="unlock"].join(",")+"⟩";
  const expr="mutation "+edit+' "/d" "/d/keys.yaml" '+ctx+" "+h;
  guard("("+expr+").file.map (·.ops) |>.getD []",list(ops));
  guard("("+expr+").notice",opt(notice,k=>"."+k));
  guard("("+expr+").acknowledgedWrite",String(commit&&returned));
  if(o.fail==="unlock")assert.ok(fs.existsSync(target+".lock"));
  const publicOps=ops.map(op=>op.startsWith(".create ")?op.replace(q(render),'""'):op);
  guard("((visibleMutation ("+expr+")).file.map (·.ops)).getD []",list(publicOps));
  if(ops.length){
    const finish=commit?"published":!cleanOK?"cleanupFailed":({mkdir:"mkdirFailed",rng:"entropyFailed",create:"createFailed"}[o.fail]??"renameFailed");
    guard("("+expr+").file.map (·.finish)","some ."+finish);
  }
}
async function main(){
  for(let n=0;n<256;n++){
    const sample=Buffer.from([n,255-n,0,255,16,127]);
    guard("hexSuffix ⟨"+list(Array.from(sample))+",rfl⟩",q(sample.toString("hex")));
  }
  let i=0;
  for(const site of ["ref","record","erase","migration"]){
    for(const opts of [{},{fail:"mkdir"},{fail:"rng"},{fail:"create"},{fail:"create",cleanupFail:true},{codes:["EACCES"]},
      {win:true,codes:["EBUSY","EPERM","EACCES"]},{win:true,codes:["EPERM","EIO"]},{win:true,codes:Array(8).fill("EBUSY")},
      {win:true,codes:Array(9).fill("EBUSY")},{fail:"unlock"},{fail:"after"}])await scenario(i++,site,opts);
    if(site!=="migration")for(const opts of [{closed:true},{fail:"read"},{missing:true}])await scenario(i++,site,opts);
  }
  for(const opts of [{unset:true},{unset:true,missing:true}])await scenario(i++,"ref",opts);
  for(const opts of [{badRecord:true},{noChange:true}])await scenario(i++,"record",opts);
  await scenario(i++,"migration",{noChange:true});
  await scenario(i++,"ref",{alternate:true});
  await scenario(i++,"record",{alternate:true,fail:"unlock"});
  fs.writeFileSync(path.join(out,"SecretFileObservations.lean"),defs.join("\n")+"\n");
  console.log("DSH credential replacement:",checked,"observations across",i,"mutations");
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(work,{recursive:true,force:true}));
