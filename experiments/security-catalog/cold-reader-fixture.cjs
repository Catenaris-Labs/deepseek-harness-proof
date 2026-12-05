// Reuse the current-generation disk reader in the scanner and parent-notice comparisons.
const fs=require("node:fs/promises");
const {scheduler}=require("node:timers/promises");
module.exports=function coldReader(compiler,dsh,fixture) {
  const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const {format,zstd,session,adoptSessionEvent,errors}=fixture;
  const engine=file("session/session-persistence-jsonl/src/index.ts"),generation=file("session/session-persistence-jsonl/src/generation.ts");
  const contract=file("session/session-persistence/src/storage-contract.ts");
  const pick=(tree,ids,env={})=>load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
  const validation=pick(contract,["assertStoredId","validateStoredEvents"],{...session,...errors,adoptSessionEvent});
  const {readStableSnapshot}=pick(generation,["identity","readStableSnapshot"]);
  const fileOps={stat:p=>fs.stat(p,{bigint:true}),readFile:(p,signal)=>fs.readFile(p,{signal})};
  const helpers=pick(engine,["assertZstdHeaderFrame","isENOENT","fileRevision","freezeStoredEvent","freezeStoredEvents","COLD_LOG_MEMO_MAX_ENTRIES",
    "ZSTD_DECODE_YIELD_INTERVAL_MS"],{brandString:x=>x});
  const Disk=methods(engine,["encodeMaterialization","encodeEventBatch","readStoredLog","decodeStoredLog","readZstdPrefix",
    "assertStoredIdentity","sameFile","locate","memoizeStoredLog"],{...format,...zstd,...validation,...session,...helpers,scheduler,stat:fs.stat,realpath:fs.realpath,
    readStableJsonlFile:(p,s)=>readStableSnapshot(p,s,fileOps),...errors});
  return (root,compression)=>Object.assign(new Disk(),{root,compression,coldLogMemo:new Map()});
};
