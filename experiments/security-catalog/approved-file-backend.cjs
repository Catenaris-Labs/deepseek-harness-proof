const assert = require("node:assert/strict");
const { AsyncLocalStorage } = require("node:async_hooks");
const crypto = require("node:crypto");
const fs = require("node:fs");
const disk = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const { promisify } = require("node:util");

// Register either tool against the pinned local and sandbox filesystem methods.


module.exports = function backend(compiler,dsh,root,waterfall) {
  const { file, load, declarations } = require("./source-fixture.cjs")(compiler, dsh);
  const { decl } = require("../lemmascript-catalog/source.cjs")(compiler);
  const active = new AsyncLocalStorage();
  const receipts = [];
  const io = file("fs/fs-local/src/fsio.ts");
  const local = file("fs/fs-local/src/index.ts");
  const sandbox = file("fs/fs-sandbox/src/index.ts");
  const bindings = {
    ...disk, ...path, ...os, ...crypto, realpath: promisify(fs.realpath.native),
    brandString: x => x, ToolArgsError: Error,
    fsErrorFromErrno: (_op,_path,error) => error,
    async receipt(from,to,op) {
      await disk[op](from,to);
      const {token,callId} = active.getStore();
      assert.ok(Number.isInteger(token));
      receipts.push({token, callId, path:to, content:await disk.readFile(to,"utf8")});
    },
  };
  bindings.link = (src,dst) => bindings.receipt(src,dst,"link");
  bindings.rename = (src,dst) => bindings.receipt(src,dst,"rename");
  function from(source, names, env = {}) {
    return load(declarations(source,names), "({"+names.join(",")+"})", {...bindings,...env});
  }
  const {HarnessError} = from(file("util/error/src/index.ts"),["HarnessError"]);
  bindings.FsError = from(file("fs/fs/src/types.ts"),["FsError"],{HarnessError}).FsError;
  const ioMethods = from(io,["expandHomePrefix","localDisplayPath","resolveLocalTarget","isENOENT",
    "isENOTDIR","isEEXIST","isPermissionError","isAbortError","errorMessage","throwIfAborted",
    "probeStats","versionOf","pathType","probe","writeIoError","throwGuardedCreateFailure",
    "removeStagingDirOrThrow","writeFileAtomic","normalizeLineEndings","readFileAbortable","readForEdit","decodeUtf8","notTextError",
    "detectLineEndings","restoreLineEndings","countOccurrences","applyLiteralEdit"], {
    // The fixture exercises POSIX local publication.
    copyFileDaclWin32:assert.fail, replaceFileWin32:assert.fail,
  });
  const roots = from(file("sandbox/sandbox/src/roots.ts"),["canonicalPath","additionalRoot",
    "workspaceWritableRoots","writableRoots"],{realpathSync:fs.realpathSync,statSync:fs.statSync});
  const containment = from(file("fs/fs-sandbox/src/containment.ts"),["MISSING_CODES","isMissing",
    "comparablePath","isLexicallyUnder","statIfPresent","sameIdentity","isPathUnder"]);
  const methods = (tree, names) => names.map(name=>decl(tree,name).getText()).join("\n");
  const Backend = load("class Local {"+methods(local,["resolve","withLock","withLocks","writeTarget",
    "writeText","editText","versionAfterWrite","processPath"])+"}\nclass Sandboxed extends Local {"+
    methods(sandbox,["checkedTarget","writeText","editText"])+"}", "Sandboxed", {...bindings,...ioMethods,...roots,...containment});
  const backend = Object.assign(new Backend(), {locks:new Map(), internals:{}, config:{cwd:root,diffBasisMaxBytes:1}});
  const policy = {mode:"workspace-write",workspaceRoot:root};
  let tool;
  const ctx = {fs:backend, systemPrompt:{section(){},getSectionOrder:()=>0},
    workingDirectory:{ensure:async()=>root}, tools:{register:t=>{tool=t;}},
    emit(){},waterfall};
  const helpers = {
    ...from(file("fs/tool-fs/src/mutation-result.ts"),["mutationResult"]),
    ...from(file("fs/tool-fs/src/session-cwd.ts"),["sessionResolveOptions"]),
    defineTool:x=>x,remediateFsError:e=>e,
  };
  const controller = {escalationModes:[],schemaFields:()=>({}),resolvePolicy:async()=>policy,mapError:e=>e};
  return {file,from,helpers,controller,ctx,receipts,readForEdit:ioMethods.readForEdit,
    execute:(i,args,x)=>active.run({token:i,callId:x.callId},()=>tool.execute(args,x)),
    preview:args=>tool.presentCall(args),
    async contents() {
      const rows=[];
      for(const name of (await disk.readdir(root)).sort())
        rows.push([path.join(root,name),await disk.readFile(path.join(root,name),"utf8")]);
      return rows;
    }
  };
};
