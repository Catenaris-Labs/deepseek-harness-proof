// Execute the pinned write tool and local backend against a fresh directory.
// The async context tags a successful hard link with the pipeline token which
// reached the body, independently of the file name and bytes read from disk.
const assert = require("node:assert/strict");
const { AsyncLocalStorage } = require("node:async_hooks");
const crypto = require("node:crypto");
const fs = require("node:fs");
const disk = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const { promisify } = require("node:util");
const { literal } = require("./oracle.cjs");

module.exports = async function approvedWriteDisk(compiler, dsh, parent, occupied) {
  const { file, load, declarations } = require("./source-fixture.cjs")(compiler, dsh);
  const { decl } = require("../lemmascript-catalog/source.cjs")(compiler);
  const active = new AsyncLocalStorage();
  const receipts = [];
  const files = ["first.txt", "第二份.txt", "third.txt"];
  const texts = ["alpha", "正文🙂", ""];
  const seed = "preexisting bytes";
  const root = await disk.realpath(await disk.mkdtemp(path.join(parent, "write-")));
  if (occupied) await disk.writeFile(path.join(root, files[1]), seed);
  const io = file("fs/fs-local/src/fsio.ts");
  const local = file("fs/fs-local/src/index.ts");
  const sandbox = file("fs/fs-sandbox/src/index.ts");
  const bindings = {
    ...disk, ...path, ...os, ...crypto, realpath: promisify(fs.realpath.native),
    brandString: x => x, ToolArgsError: Error,
    fsErrorFromErrno: (_op,_path,error) => error,
    async link(from,to) {
      await disk.link(from,to);
      const {token,callId} = active.getStore();
      assert.ok(Number.isInteger(token));
      receipts.push({token, callId, path:to, content:await disk.readFile(to,"utf8")});
    },
  };
  function from(source, names, env = {}) {
    return load(declarations(source,names), "({"+names.join(",")+"})", {...bindings,...env});
  }
  const {HarnessError} = from(file("util/error/src/index.ts"),["HarnessError"]);
  bindings.FsError = from(file("fs/fs/src/types.ts"),["FsError"],{HarnessError}).FsError;
  const ioMethods = from(io,["expandHomePrefix","localDisplayPath","resolveLocalTarget","isENOENT",
    "isENOTDIR","isEEXIST","isPermissionError","isAbortError","errorMessage","throwIfAborted",
    "probeStats","versionOf","pathType","probe","writeIoError","throwGuardedCreateFailure",
    "removeStagingDirOrThrow","writeFileAtomic","normalizeLineEndings"], {
    // Every destination is create-if-absent. These optional native backends
    // must never be invoked under this intent.
    copyFileDaclWin32:assert.fail, replaceFileWin32:assert.fail,
  });
  const roots = from(file("sandbox/sandbox/src/roots.ts"),["canonicalPath","additionalRoot",
    "workspaceWritableRoots","writableRoots"],{realpathSync:fs.realpathSync,statSync:fs.statSync});
  const containment = from(file("fs/fs-sandbox/src/containment.ts"),["MISSING_CODES","isMissing",
    "comparablePath","isLexicallyUnder","statIfPresent","sameIdentity","isPathUnder"]);
  const methods = (tree, names) => names.map(name=>decl(tree,name).getText()).join("\n");
  const Backend = load("class Local {"+methods(local,["resolve","withLock","withLocks","writeTarget",
    "writeText","versionAfterWrite","processPath"])+"}\nclass Sandboxed extends Local {"+
    methods(sandbox,["checkedTarget","writeText"])+"}", "Sandboxed", {...bindings,...ioMethods,...roots,...containment});
  const backend = Object.assign(new Backend(), {locks:new Map(), internals:{}, config:{cwd:root,diffBasisMaxBytes:1}});
  const policy = {mode:"workspace-write",workspaceRoot:root};
  let tool;
  const ctx = {fs:backend, systemPrompt:{section(){},getSectionOrder:()=>0},
    workingDirectory:{ensure:async()=>root}, tools:{register:t=>{tool=t;}},
    emit(){},waterfall:async ev=>{assert.equal(ev,"fs/write-intent");return {kind:"createIfAbsent"};}};
  const helpers = {
    ...from(file("fs/tool-fs/src/mutation-result.ts"),["mutationResult"]),
    ...from(file("fs/tool-fs/src/session-cwd.ts"),["sessionResolveOptions"]),
    defineTool:x=>x,remediateFsError:e=>e,
  };
  const apply = from(file("fs/tool-fs/src/write.ts"),["applyWriteTool","parseWriteArgs"],helpers);
  apply.applyWriteTool(ctx,{escalationModes:[],schemaFields:()=>({}),resolvePolicy:async()=>policy,mapError:e=>e});
  assert.equal(tool.name,"write");
  return {
    receipts, files, texts, occupied,
    dispose:()=>disk.rm(root,{recursive:true,force:true}),
    args:i=>({file_path:files[i],content:texts[i]}),
    execute:(i,args,x)=>active.run({token:i,callId:x.callId},()=>tool.execute(args,x)),
    async contents() {
      const rows=[];
      for (const name of (await disk.readdir(root)).sort())
        rows.push([path.join(root,name),await disk.readFile(path.join(root,name),"utf8")]);
      return rows;
    },
    // The fixture starts with three distinct relative names. Each received
    // request is issued once. Duplicate gateway answers do not install again.
    definitions(scope) {
      const rootTerm = literal(root);
      const prefix = literal(root+path.sep);
      const existing = occupied ? 'if p = '+literal(path.join(root,files[1]))+' then some (.file "seed") else ' : '';
      return [
        'private def '+scope+'run : ApprovedWrite.Run := ⟨'+
          '(fun name => some ⟨'+prefix+' ++ name,'+prefix+' ++ name⟩),'+
          '⟨(fun p => some ⟨p,p⟩),id,some,'+rootTerm+',fun p r => some (p.startsWith (r ++ '+literal(path.sep)+'))⟩,'+
          'some ⟨"workspace-write",'+rootTerm+',none,none⟩,.create,'+
          '⟨(fun p => '+existing+'some .missing),fun _ => true,false,"posix",false⟩,⟨true,.ok,true⟩⟩',
      ];
    },
    seedRows: occupied ? [[path.join(root,files[1]),seed]] : [],
  };
};
