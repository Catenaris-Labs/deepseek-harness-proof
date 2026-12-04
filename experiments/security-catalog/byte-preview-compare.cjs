// The filesystem service sees nominal workspace paths. Node opens only the
// fixture's temporary file; its real streams enforce inclusive byte ranges.
const assert = require("node:assert/strict");
const fs = require("node:fs"), fsp = require("node:fs/promises"), path = require("node:path");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,root);
const {oracle} = require("./oracle.cjs");
const api = file("api/workspace-files/src/index.ts");
const local = file("fs/fs-local/src/index.ts"), io = file("fs/fs-local/src/fsio.ts");
class FsError extends Error { constructor(msg,code){super(msg);this.code=code;} }
class RemoteError extends Error { constructor(code,msg){super(msg);this.code=code;} }
const env = {Remote:()=>{},RemoteError,NUL:"\0",posix:path.posix,win32:path.win32,
  integerAtLeast:load(declarations(api,["integerAtLeast"]),"integerAtLeast",{RemoteError})};
const Service = methods(api,["inspect","locateFile","readBytes","relativePath","statOf","resolveWindow"],env);
const hostArtifact=require("./workspace-watch-descriptor.cjs").loadWorkspaceHost(root);
const byteMethod=require("./byte-access-descriptor.cjs")(hostArtifact,out);
assert.equal(byteMethod.result.mode,"strict");
assert.equal(typeof byteMethod.result.encode,"function");
const gateway=file("api/gateway/src/index.ts"), rpcHost=file("client/connection/src/rpc-host.ts");
const encode=load(declarations(gateway,["encodeRpcResult"]),"encodeRpcResult");
const full=load(declarations(rpcHost,["fullResponse"]),"fullResponse");
const wire=oracle(out,"ByteWireObservations","BytePreview",["open BytePreview"]);
const defs = [
  "open BytePreview",
  'private def db : WatchScope.Store := ⟨fun _ => some (some 1),fun _ => some "/workspace",fun _ => none,fun _ => none,none⟩',
  'private def paths : Paths := ⟨fun p => if p == "entry" then some p else none, fun base rel => if base == "/workspace/base" then some ("/workspace/" ++ rel) else none⟩',
  'private def f (fault : String) (size : Option Nat) (prior : Nat) (bytes : Bytes) : Fs :=',
  '  ⟨fun _ => fault != "root",fun _ p => if fault == "lstat" then none else some (if fault == "link" then "symlink" else "file"),',
  '   fun _ p => if fault == "resolve" then none else some (if p == "base" then "/workspace/base" else "/workspace/entry"),',
  '   fun _ => if fault == "stat" then none else some ⟨if fault == "dir" then "directory" else "file","api-v",size⟩,',
  '   fun _ => if fault == "openKind" then none else some prior,',
  '   fun _ begin last => if fault == "stream" then none else some [fromFile bytes begin (last+1-begin)]⟩'
];
const check = oracle(out,"BytePreviewObservations","BytePreview",defs);
const q = JSON.stringify, opt = x=>x===undefined?"none":"(some "+x+")", bytes = a=>"["+[...a].join(",")+"]";
async function run(tmp,{range,base,fault="",data=[1,2,3,4,5,6],initial=data,size=data.length,unknown=false,pathArg="entry"}={}) {
  const disk = path.join(tmp,"sample");
  await fsp.writeFile(disk,Buffer.from(initial));
  const cap=4,wholeCap=7, controller=new AbortController(), signal=controller.signal;
  let opened=0;
  const native = load(declarations(io,["throwIfAborted","isAbortError","statRegularFile","readWholeBytes","readByteWindow"]),
    "({readWholeBytes,readByteWindow})",{FsError,fsErrorFromErrno:(_verb,_display,e)=>e,
      stat:async key=>{assert.equal(key,"/workspace/entry");const st=await fsp.stat(disk);
        return fault==="openKind"?{size:st.size,isFile:()=>false}:st;},
      createReadStream:(key,opts)=>{assert.equal(key,"/workspace/entry");assert.equal(opts.signal,signal);opened++;
        if(fault==="stream")return (async function*(){throw new FsError("fixture","FS_IO")})();
        return fs.createReadStream(disk,{...opts,highWaterMark:2});}});
  const Local = methods(local,["readBytes","readByteRange","processPath"],native);
  const host = Object.assign(new Local(),{internals:{inspectReadBytesAfterStat:async()=>{
    if (initial!==data) await fsp.writeFile(disk,Buffer.from(data));
  }}, resolve:async (p,opts)=>{
    assert.equal(opts.signal,signal);
    if(opts.cwd===undefined){assert.equal(p,"/workspace");if(fault==="root")throw new FsError("root","FS_IO");return {targetKey:p};}
    assert.equal(opts.cwd,"/workspace");
    if(fault==="resolve")throw new FsError("resolve","FS_IO");
    const key=path.posix.resolve(opts.cwd,p);return {targetKey:key,displayPath:key};
  }, lstat:async(_p,opts,sig)=>{assert.equal(opts.cwd,"/workspace");assert.equal(sig,signal);
    return fault==="lstat"?undefined:{type:fault==="link"?"symlink":"file"};},
  stat:async(_target,sig)=>{assert.equal(sig,signal);
    return fault==="stat"?undefined:{type:fault==="dir"?"directory":"file",version:"api-v",size:unknown?undefined:size};}});
  const service=Object.assign(new Service(),{ctx:{fs:host},config:{maxBytes:cap,maxFileBytes:wholeCap}});
  let value;
  try {
    value=await service.readBytes({sessionId:"S",workspaceRoot:"/workspace"},pathArg,
      {...range===undefined?{}:{range},...base===undefined?{}:{baseFile:base}},signal);
  } catch(e){if(!(e instanceof FsError || e instanceof RemoteError))throw e;}
  const valueTerm=value===undefined?"none":"some ⟨"+[q(value.absolutePath),q(value.version),opt(value.bytes),value.offset,
    bytes(value.data),value.eof].join(",")+"⟩";
  const rangeTerm=range===undefined?"none":"(some ("+opt(range.offset)+","+opt(range.length)+"))";
  const model="(f "+q(fault)+" "+opt(unknown?undefined:size)+" "+initial.length+" "+bytes(data)+")";
  check.observe("(preview db "+model+" paths 4 7 \"S\" "+q(pathArg)+" "+opt(base===undefined?undefined:q(base))+" "+rangeTerm+" == "+valueTerm+")",true);
  if(value!==undefined) {
    for(const pad of [0,3]) {
      const original=[...value.data], storage=new Uint8Array(original.length+2*pad).fill(0xfb);
      storage.set(original,pad);
      const view=storage.subarray(pad,pad+original.length);
      const encoded=encode({...value,data:view},byteMethod.result);
      assert.equal(encoded.attachments.length,1); assert.equal(encoded.attachments[0].bytes,view);
      const response=full("fixture-rpc",encoded);
      storage.fill(0xfc);
      const parts=await response.formData();
      assert.deepEqual([...parts.keys()],["bytes-0","metadata"]);
      const meta=JSON.parse(parts.get("metadata"));
      const expected={...value,data:null};
      assert.deepEqual(meta,{type:"server-response",rpcId:"fixture-rpc",result:{ok:true,value:expected},
        attachments:[{path:["data"],codec:"bytes",part:"bytes-0"}]});
      const field=meta.result.value,attachment=meta.attachments[0];
      const blob=parts.get(attachment.part);
      const payload=[...new Uint8Array(await blob.arrayBuffer())];
      const result='⟨'+[q(field.absolutePath),q(field.version),opt(field.bytes),field.offset,field.eof,
        '['+attachment.path.map(q).join(',')+']',q(attachment.part),bytes(payload)].join(',')+'⟩';
      const report='⟨'+[q(value.absolutePath),q(value.version),opt(value.bytes),value.offset,bytes(original),value.eof].join(',')+'⟩';
      wire.observe("(pack "+report+" == "+result+")",true);
    }
  }
  if(value!==undefined)assert.equal(opened,1);
  if(["root","resolve","lstat","link","stat","dir","openKind"].includes(fault))assert.equal(opened,0);
}
(async()=>{
  const tmp=await fsp.mkdtemp(path.join(out,"byte-preview-"));
  try {
    for(const range of [undefined,{},{offset:2,length:3},{offset:5,length:1},{offset:6},{offset:9,length:2},
      {length:0},{length:5},{offset:Number.MAX_SAFE_INTEGER,length:1}])
      for(const unknown of [true,false])for(const base of [undefined,"base"])await run(tmp,{range,unknown,base});
    for(const range of [undefined,{length:2}])for(const fault of ["root","resolve","lstat","link","stat","dir","openKind","stream"])
      await run(tmp,{range,fault});
    for(const length of [0,6,7,8,10])for(const origin of [0,7,8])
      await run(tmp,{initial:Array(origin).fill(9),data:Array.from({length},(_,i)=>i),size:origin});
    for(const range of [undefined,{offset:2,length:3}]) {
      await run(tmp,{range,data:[240,241,3,4,5,255]});
      await run(tmp,{range,pathArg:""});
      await run(tmp,{range,base:"base",pathArg:"/absolute"});
      await run(tmp,{range,size:2});
    }
    const svc = Object.assign(new Service(),{config:{maxBytes:4}});
    function field(n) {
      if(n===undefined) return ".absent";
      if(!Number.isSafeInteger(n)) return ".unsafeNumber";
      return "(.integer ("+n+"))";
    }
    for(const offset of [undefined,-1,0,0.5,2,Number.MAX_SAFE_INTEGER-1,Number.MAX_SAFE_INTEGER,
      Number.MAX_SAFE_INTEGER+1,Infinity])for(const length of [undefined,-1,0,1,2,4,5,2.5]) {
      let result = "none";
      try {
        const window=svc.resolveWindow({offset,length},"entry");
        result="some (.window "+window.offset+" "+window.length+")";
      } catch(e){if(!(e instanceof RemoteError))throw e;}
      check.observe("(wireWindow 4 "+field(offset)+" "+field(length)+" == "+result+")",true);
    }
    await require("./byte-access-compare.cjs")(compiler,root,out,byteMethod,full);
    console.log("Workspace byte preview and Node stream observations:",check.write());
    console.log("Generated byte codec and HTTP multipart observations:",wire.write());
  } finally { await fsp.rm(tmp,{recursive:true,force:true}); }
})().catch(e=>{console.error(e);process.exitCode=1;});
