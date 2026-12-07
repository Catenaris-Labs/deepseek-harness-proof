const assert = require("node:assert/strict");
const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {file, load, declarations, methods} = require("./source-fixture.cjs")(compiler, root);
const tree = file("attachment/attachment-local/src/store.ts");
const api = file("attachment/attachment-local/src/index.ts");
const functions = ["ID_PATTERN","digest","displayName","ensureReference","normalizedImagePath","inspectMetadata",
  "prepareImageFile","commitPreparedImageFile","publishImmutableObject","stageImmutableObject","publishStagedObject",
  "digestFile","removeTemporary"];
const q = JSON.stringify;
const home = "/dsh", uuid = "00000000-0000-4000-8000-000000000001";
const original = Buffer.from([21,22]), normalized = Buffer.from([91,92,93]);
const hash = crypto.createHash("sha256").update(normalized).digest("hex");
const rootDir = path.posix.join(home,"attachments","v1");
const shard = path.posix.join(rootDir,"objects",hash.slice(0,2));
const target = path.posix.join(shard,hash);
const tmp = path.posix.join(rootDir,"tmp",uuid);
const lines = ["import ImageStoreAuthority","open HarnessSecurity.ImageStoreAuthority HarnessSecurity.ImageStoreIR",
  "open HarnessSecurity.ImageStoreProgram","private def backend : Store :=",
  '  ⟨"/dsh",'+q(uuid)+',String.intercalate "/",fun _ => '+q(hash)+',8,fun _ => some "image/png",fun _ _ => some [91,92,93]⟩'];
function memoryStore(mode) {
  let trace = [], operands = [], stageBytes;
  function record(op,resource,reply="ok") {
    trace.push("(."+op+",."+reply+")");
    operands.push("("+resource+",."+reply+")");
  }
  function request(op,resource) {
    const failed = mode === op;
    record(op,resource,failed?"failed":"ok");
    if (failed) throw Error("IO failure");
  }
  const env = {
    ...path.posix, AttachmentError:Error, brandString:x=>x, createHash:crypto.createHash, randomUUID:()=>uuid,
    constants:fs.constants, detectImage:async()=>({mediaType:"image/png",width:1,height:1}),
    normalizeImage:async data=>{assert.deepEqual(data,original);return {data:normalized,width:1,height:1,mediaType:"image/png"};},
    ensureDurableHome:async p=>{request("home",".home "+q(p));return p;},
    ensureDurableDirectory:async (p,b)=>request(p===shard?"objectDir":"stagingDir",".directory "+q(p)+" "+q(b)),
    open:async (p,flags,modeBits)=>{
      assert.equal(flags,fs.constants.O_CREAT|fs.constants.O_EXCL|fs.constants.O_WRONLY);
      request("create",".createExclusive "+q(p)+" "+modeBits);
      return {
        writeFile:async bytes=>{request("write",".writeHandle "+q(p)+" "+q([...bytes]));stageBytes=Buffer.from(bytes);},
        sync:async()=>request("flush",".syncHandle "+q(p)),close:async()=>request("close",".closeHandle "+q(p))
      };
    },
    link:async (src,dst)=>{
      assert.deepEqual(stageBytes,normalized);
      if (["existing","checksum"].includes(mode)) {
        record("link",".link "+q(src)+" "+q(dst),"exists");
        throw Object.assign(Error("exists"),{code:"EEXIST"});
      }
      request("link",".link "+q(src)+" "+q(dst));
    },
    createReadStream:p=>{
      const bytes=mode==="checksum"?original:normalized;
      record("hashExisting",".checkDigest "+q(p)+" "+q(hash),mode==="checksum"?"failed":"ok");
      return [bytes];
    },
    unlink:async p=>request("unlinkStage",".unlink "+q(p)),
    chmod:async (p,m)=>request("protect",".chmod "+q(p)+" "+m),
    syncDirectory:async p=>request(p===shard?"syncShard":"syncObjects",".syncDirectory "+q(p))
  };
  const bindings = load(declarations(tree,functions), "({prepareImageFile,commitPreparedImageFile})",env);
  const Service = methods(api,["saveImage"],bindings);
  const service = Object.assign(new Service(),{root:rootDir,compression:{run:f=>f()},
    imageLimits:{maxImageBytes:8},normalizationPolicy:{}});
  return {service,trace,operands};
}
async function trial(mode) {
  const {service,trace,operands} = memoryStore(mode);
  const input = {data:original,mediaType:mode==="wrongMedia"?"image/jpeg":"image/png",name:"label.jpg"};
  if (mode==="empty") input.data=Buffer.alloc(0);
  let ref, error;
  try { ref=await service.saveImage(input); } catch (e) {error=e;}
  if (["empty","wrongMedia"].includes(mode)) {
    assert.ok(error);assert.deepEqual(trace,[]);
    lines.push("#guard (prepared backend ⟨"+q([...input.data])+","+q(input.mediaType)+','+q(input.name)+"⟩).isNone");
    return;
  }
  const ok=["new","existing"].includes(mode);
  if (ok) {assert.ifError(error);assert.equal(ref.attachmentId,"sha256:"+hash);assert.equal(ref.bytes,normalized.length);}
  else assert.ok(error);
  const ops="["+trace.join(",")+"]", resources="["+operands.join(",")+"]";
  const replies=trace.map(item=>item.slice(item.indexOf(",")+1,-1));
  const host="(fun hist _ => (["+replies.join(",")+"] : List Reply)[hist.length]?.getD .failed)";
  lines.push("#guard prepared backend ⟨"+q([...input.data])+","+q(input.mediaType)+","+q(input.name)+"⟩ == some [91,92,93]",
    "#guard execute "+host+" [] (program true) == (."+(ok?"ok":"failed")+","+ops+")",
    "#guard (paths (program true)).contains (."+(ok?"ok":"failed")+","+ops+")",
    "#guard lower backend [91,92,93] "+ops+" == "+resources);
  if (ok) {
    assert.ok(operands.some(x=>x.includes(q(target))&&x.includes(q(tmp))));
    lines.push("#guard "+ops+" == HarnessSecurity.ImageStoreTrace.publication "+(mode==="existing"));
  }
}
module.exports = {memoryStore,hash,uuid};
if (require.main === module) (async()=>{
  const modes=["new","existing","empty","wrongMedia","stagingDir","write","flush","objectDir","link","checksum","protect","syncShard","syncObjects"];
  for (const m of modes) await trial(m);
  fs.writeFileSync(path.join(out,"ImageStoreObservations.lean"),lines.join("\n")+"\n");
  console.log(modes.length+" attachment-store source executions, "+lines.filter(s=>s.startsWith("#guard")).length+" Lean comparisons");
})().catch(e=>{console.error(e);process.exitCode=1;});
