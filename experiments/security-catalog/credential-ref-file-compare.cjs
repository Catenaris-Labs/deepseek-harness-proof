// Exercise a real owner-only temporary file, native YAML, the watcher and the
// locked writer, using the parent fixture's stock reflected RPC and Models UI.
const fs = require("node:fs/promises");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createRequire} = require("node:module");
const {oracle} = require("./oracle.cjs");
function localProvider({root,file,methods,read}) {
  const req = createRequire(path.join(root,"packages/credentials/credentials-local/package.json"));
  const pkg = process.env.DSH_YAML_ROOT || "yaml";
  assert.equal(req(path.join(pkg,"package.json")).version,"2.9.0");
  const yaml = req(pkg);
  const local = file("credentials/credentials-local/src/index.ts");
  const brands = read(file("credentials/credentials/src/index.ts"),["REF_PATTERN","KEY_SEGMENT_PATTERN","credentialRef",
    "isCredentialRefName","credentialKey","parseCredentialKey"],{brandString:v=>v});
  const helpers = read(local,["DOCUMENT_VERSION","parseCredentialsDocument","parseRefs","parseRecords","asSection",
    "parseRecord","assertFields","parseRecordEnv","assertJsonValue","describeYamlError","sameJsonValue",
    "GROUP_OTHER_BITS","assertOwnerOnly","isENOENT","renderRecord","assertStorableApiKey","renderRef","mutableDocument","deleteSectionEntry"],
    {...brands,...yaml,process,stat:fs.stat,canonicalizeWatchPath:fs.realpath});
  let onContention;
  const setContentionObserver = fn => {onContention=fn;};
  const atomic = read(file("util/atomic-write/src/index.ts"),["WINDOWS_TRANSIENT_RENAME_ERRORS",
    "WINDOWS_RENAME_RETRY_INITIAL_MS","WINDOWS_RENAME_RETRY_MAX_MS",
    "WINDOWS_RENAME_RETRY_LIMIT","DEFAULT_LOCK_WAIT_MS","LOCK_RETRY_INITIAL_MS","LOCK_RETRY_MAX_MS","renameAtomicTemp",
    "isTransientWindowsRenameError","writeFileAtomic","isLockContention","holderExited","readLockRecord","takeOverExitedLock",
    "FileLockError","withFileLock"],{...fs,dirname:path.dirname,process,
    ...read(file("util/error/src/index.ts"),["HarnessError"]),createHash:require("node:crypto").createHash,
    wait:(...args)=>{onContention?.();return require("node:timers/promises").setTimeout(...args);},
    randomBytes:require("node:crypto").randomBytes});
  const launch = read(file("util/launch-environment/src/index.ts"),["DSH_LAUNCH_ENVIRONMENT_KEY","SOURCE_ORDER",
    "lookupKey","createLaunchEnvironmentSnapshot","launchEnvironmentOf"]);
  const environment = launch.createLaunchEnvironmentSnapshot([
    {source:"process",values:{GHOST:"ambient"}},{source:"user-env",values:{FALLBACK:"fallback"}}
  ]);
  const Local = methods(local,["set","unset","write","enqueue","isClosed","refresh","reconcileFromDisk",
    "warnIgnoredKeys","changedRefs","changedRecords","modifyRecord","deleteRecord","readRecord","listRecords","describeRecord","describe","inherited","dotenvFallback"],{...helpers,...brands,...atomic,...launch,
    ...read(local,["maskCredential"]),
    DOCUMENT_LOCK_WAIT_MS:30000,mkdir:fs.mkdir,dirname:path.dirname,readFile:fs.readFile});
  return {yaml,helpers,environment,Local,setContentionObserver};
}
module.exports = async function compare({root,out,file,methods,read,controller,model,id,invoke,reply}) {
  const {yaml,helpers,environment,Local,setContentionObserver} = localProvider({root,file,methods,read});
  const checks = oracle(out,"CredentialRefFileObservations","CredentialRefFile",["open CredentialRefFile",
    'private def outcome (r : Except CredentialRefresh.Diagnostic Store) := match r with | .error e => #[e.name,e.message] | .ok _ => #[]']);
  const q = JSON.stringify;
  const rowTerm = (k,v) => "(" + q(k) + "," + (typeof v === "string" ? "(.text "+q(v)+")" : "(.other "+q(q(v))+")") + ")";
  const sectionTerm = v => v === undefined ? ".absent" : v === null ? ".nullValue" :
    (typeof v !== "object" || Array.isArray(v)) ? "(.malformed "+q(q(v))+")" :
      "(.mapping ["+Object.entries(v).map(([k,x])=>rowTerm(k,x)).join(",")+"])";
  const dir = await fs.mkdtemp(path.join(out,"ref-document-"));
  const filename = path.join(dir,"credentials.yaml");
  const sentinel = "version: 1\nrefs: {PREVIOUS: seed}\n";
  async function sample(section,doc,refValue,alias=false) {
    await fs.writeFile(filename,doc,{mode:0o600});
    const notes=[],warnings=[];
    const fresh = () => Object.assign(new Local(),{spec:{filename},text:sentinel,
      values:new Map([["PREVIOUS","seed"]]),records:new Map(),operations:Promise.resolve(),closed:false,
      ctx:{get:()=>environment,logger:{warn:(...args)=>warnings.push(args)}},notifyUpdated:k=>notes.push(k),notifyRecordUpdated:()=>assert.fail()});
    const watcher = fresh();
    await watcher.refresh();
    const arg = sectionTerm(section);
    const parsed = "parse "+q(filename)+" "+arg;
    const error = warnings[1]?.[0];
    checks.observe("outcome ("+parsed+")", error ? [error.name,error.message] : []);
    if (error) {
      assert.deepEqual(warnings[0],["credentials-local: reload failed at %s; keeping the last good document",filename]);
      assert.deepEqual([...watcher.values],[["PREVIOUS","seed"]]);
      assert.equal(watcher.text,sentinel);
      assert.deepEqual(notes,[]);
    } else {
      const entries = [...watcher.values];
      checks.observe("(match "+parsed+" with | .ok rs => rs.map (fun (e : String × String) => #[e.1,e.2]) | .error _ => []).toArray",
        entries.map(([k,v])=>[k,v]));
      assert.equal(watcher.text,doc);
    }
    controller.ctx={get:()=>watcher};
    const names = ["A","PREVIOUS","FIRST","GHOST","FALLBACK"];
    const badges = await invoke("describe",names);
    assert.equal(badges.ok,true);
    const old = '⟨some '+q(sentinel)+',[("PREVIOUS","seed")]⟩';
    const units = x => "["+Array.from(x,c=>c.codePointAt(0)).join(",")+"]";
    for (const [i,key] of names.entries()) {
      const env = key==="GHOST" ? "(some "+units("ambient")+")" : "none";
      const fallback = key==="FALLBACK" ? '(some ("user-env",'+units("fallback")+'))' : "none";
      const readback = "(readback "+q(filename)+" "+q(doc)+" "+old+" "+arg+" "+q(key)+" "+env+" "+fallback+")";
      const info = badges.value[key];
      checks.observe(readback+".2.configured",info.configured);
      checks.observe(readback+".2.source.toList.toArray",info.source === undefined ? [] : [info.source]);
      checks.observe(readback+".2.preview.toList.toArray.map List.toArray",
        info.masked === undefined ? [] : [Array.from(info.masked,c=>c.codePointAt(0))]);
      if(i===0)checks.observe("("+readback+".1.map Prod.snd).toArray",notes.slice());
    }
    const events=notes.slice();
    const emitted=[];
    for (const verb of ["set","unset"]) {
      await fs.writeFile(filename,doc,{mode:0o600});
      notes.length=0;
      const writer = fresh();
      controller.ctx = {get:()=>writer};
      const message = verb === "set" ? await model.storeCredential("TARGET",refValue) : await model.removeCredential("TARGET");
      await fs.access(filename+".lock").then(()=>assert.fail("lock was not released"),e=>assert.equal(e.code,"ENOENT"));
      const change = verb === "set" ? "(.set "+q(refValue)+")" : ".unset";
      const node = alias || section === null ? ".scalarOrAlias" : section === undefined ? ".missing" : ".collection";
      const reason = "(CredentialRpc.reason \"TARGET\" "+change+' true (editMessage '+q(filename)+' "TARGET" '+arg+" "+node+" "+(verb === "unset")+"))";
      checks.observe("(CredentialRpc.wire "+q(id)+" "+reason+").text == "+q(reply()),true);
      checks.observe("(CredentialRpc.modelsMessage "+reason+").toList.toArray",message === undefined ? [] : [message]);
      if (error) {
        assert.equal(message,error.message);
        assert.equal(await fs.readFile(filename,"utf8"),doc);
        assert.deepEqual([...writer.values],[["PREVIOUS","seed"]]);
        assert.deepEqual(notes,[]);
      } else {
        if(message !== undefined) {
          assert.ok(alias || section === null);
          assert.equal(await fs.readFile(filename,"utf8"),doc);
          assert.deepEqual(notes,events);
        }
        assert.deepEqual([...helpers.parseCredentialsDocument(await fs.readFile(filename,"utf8"),filename).refs],[...writer.values]);
      }
      emitted.push(reply());
    }
    return {emitted,error:error?.message,badges:badges.value,events};
  }
  try {
    const paired = secret => [undefined,null,{},[secret],secret,42,
      {A:secret,TARGET:"old",_OK2:"🚀"},
      {A:secret,B:"",C:{private:secret}},
      {A:secret,B:{private:secret},C:""},
      {A:secret,"bad-name":{private:secret},Z:""},
      {"é":secret,A:""}, {A:false}, {A:null}, {A:[secret]},
      Object.fromEntries([["__proto__",secret],["constructor",secret]])];
    const a=paired("first fixture"),b=paired("另一份🔑");
    for(let i=0;i<a.length;i++){
      const outputs=[];
      for(const [section,value] of [[a[i],"new A"],[b[i],"new B"]]){
        const doc=yaml.stringify({version:1,...section===undefined?{}:{refs:section}});
        outputs.push(await sample(section,doc,value));
      }
      assert.deepEqual(outputs[0].emitted,outputs[1].emitted);
      assert.equal(outputs[0].error,outputs[1].error);
      if(outputs[0].error)assert.deepEqual(outputs[0].badges,outputs[1].badges);
    }
    await sample({FIRST:"aliased",NEXT:"aliased"},"version: 1\nrefs:\n  FIRST: &shared aliased\n  NEXT: *shared\n","new");
    for (const refs of [{TARGET:"anchored",A:"sibling"},{A:"only"}]) {
      const doc="version: 1\nseed: &shared "+JSON.stringify(refs)+"\nrefs: *shared\n";
      await sample(refs,doc,"new",true);
    }
    const masks=[];
    for(const part of ["11111111","22222222","short"]){
      const refs={A:"sk-12345"+part+"6789"};
      masks.push(await sample(refs,yaml.stringify({version:1,refs}),"new"));
    }
    assert.deepEqual(masks[0].badges,masks[1].badges);
    assert.deepEqual(masks[0].events,masks[1].events);
    assert.notEqual(masks[0].badges.A.masked,masks[2].badges.A.masked);
    await require("./credential-record-file-compare.cjs")({yaml,Local,helpers,filename,out,controller,model,id,reply,setContentionObserver});
    console.log(checks.write()+" local credential reference file observations");
  } finally {
    await fs.rm(dir,{recursive:true,force:true});
  }
};

module.exports.localProvider = localProvider;
