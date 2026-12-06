// Load the fixed TS format packages without booting a Cordis application.
// Every local module read below is checked against the submodule commit.
const fs = require("node:fs");
const path = require("node:path");
const {execFileSync} = require("node:child_process");
const {createHash} = require("node:crypto");
module.exports = function(compiler,dsh,sessionClock=Date) {
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  const files = new Map(), modules = new Map();
  const commit = "f8448f2581ced8b5ca48bb1ac9782e8ad7587057";
  const tree = execFileSync("git",["-C",dsh,"ls-tree","-r","-z",commit,"packages"],{maxBuffer:16*1024*1024}).toString();
  for (const row of tree.split("\0").filter(Boolean)) {
    const [meta,name]=row.split("\t"); files.set(name,meta.split(" ")[2]);
  }
  const pkg = "session/session-persistence-jsonl/src/";
  function source(name) {
    const key = path.normalize("packages/"+name);
    if (modules.has(key)) return modules.get(key);
    const raw = fs.readFileSync(path.join(dsh,key));
    const hash = createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
    if (files.get(key)!==hash) throw Error("unverified DSH source "+key);
    const output=ts.transpileModule(raw.toString(),{compilerOptions:{module:ts.ModuleKind.CommonJS,
      target:ts.ScriptTarget.ES2022}}).outputText;
    const mod={exports:{}};modules.set(key,mod.exports);
    function dependency(id) {
      if (id.startsWith("node:")) return require(id);
      if (id==="@js-temporal/polyfill") return {Temporal:globalThis.Temporal};
      if (id.startsWith(".")) return source(path.join(path.dirname(name),id));
      if (id==="@deepseek-ai/cordis") return {Service:class {constructor(ctx){this.ctx=ctx;}},Context:class {static filter=Symbol.for("fixture.cordis.filter");}};
      if (id==="@deepseek-ai/dsh-scope") return source("core/scope/src/index.ts");
      if (id==="@deepseek-ai/dsh-session") return session;
      if (id==="@deepseek-ai/dsh-session-persistence") return source("session/session-persistence/src/errors.ts");
      if (id==="@deepseek-ai/dsh-llm") return {}; // Historical stream migrations are never called.
      if (id==="@deepseek-ai/dsh-compaction-image-offload/projection") return source("compaction/compaction-image-offload/src/projection.ts");
      if (id==="@deepseek-ai/dsh-brand") return source("util/brand/src/index.ts");
      if (id==="@deepseek-ai/dsh-util-time") return source("util/time/src/instant.ts");
      if (id.startsWith("@deepseek-ai/dsh-util-")) return source("util/"+id.split("dsh-util-")[1]+"/src/index.ts");
      if (id.startsWith("@deepseek-ai/dsh-session-format")) {
        const family=id.slice("@deepseek-ai/dsh-".length);
        return source("session/"+family+"/src/"+(family==="session-format-catalog"?"generated":"index")+".ts");
      }
      throw Error("unexpected Session format import "+id+" in "+name);
    }
    Function("require","module","exports","Date",output)(dependency,mod,mod.exports,
      name==="core/session/src/index.ts"?sessionClock:Date);
    modules.set(key,mod.exports); return mod.exports;
  }
  const session={...source("core/session/src/known-event-types.ts"),...source("core/session/src/types.ts")};
  const core=source("core/session/src/index.ts");
  return {get ToolCallRecovery(){return source("core/session/src/repair.ts").ToolCallRecovery;},
    get interruptedTurnClosers(){return source("core/session/src/repair.ts").interruptedTurnClosers;},
    get SessionPreparation(){return source("core/session/src/preparation.ts").SessionPreparation;},
    stockProjections:source("session/session-format-catalog/src/message-projections.ts").currentSessionMessageProjections,
    deriveEventMessage:source("core/session/src/surface.ts").deriveEventMessage, foldSurface:source("core/session/src/surface.ts").foldSurface, Session:core.Session, SessionStore:core.SessionStore, appendPluginRecord:core.appendPluginRecord,
    createToolResultMessage:source("llm/llm/src/message.ts").createToolResultMessage,
    sessionFormatLogFilename:source("session/session-format/src/filename.ts").sessionFormatLogFilename, adoptSessionEvent:core.adoptSessionEvent, format:source(pkg+"format.ts"),
    zstd:source(pkg+"zstd.ts"),session,errors:source("session/session-persistence/src/errors.ts")};
};
