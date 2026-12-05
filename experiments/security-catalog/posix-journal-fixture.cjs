// Actual JSONL/zstd materialization, file and directory sync and cold reads.
module.exports=function journalIO(compiler,dsh,fixture,source) {
  const fs=require("node:fs/promises"), {dirname}=require("node:path"), {randomBytes}=require("node:crypto");
  const Disk=source.methods(source.file("session/session-persistence-jsonl/src/index.ts"),
    ["persistBatch","materialize","materializePosix","syncDirPosix","writeSyncedTempFile",
      "encodeMaterialization","encodeEventBatch","appendLines","rollbackAppend"],
    {...fixture.format,...fixture.zstd,...fs,dirname,randomBytes});
  return {Disk,reader:require("./cold-reader-fixture.cjs")(compiler,dsh,fixture)};
};
