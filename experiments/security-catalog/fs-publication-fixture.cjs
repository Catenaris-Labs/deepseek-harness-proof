// Keep the actual staging and publication control flow while allowing callers
// to supply in-memory implementations of the Node filesystem boundary.
module.exports = function publicationFixture({load,decl,fsio}) {
  return load("function make(env){const {throwIfAborted,mkdir,dirname,join,basename,chmod,open,randomUUID,"+
    "copyFileDaclWin32,replaceFileWin32,link,lstat,rm,rename,isENOENT,isAbortError,writeIoError,throwGuardedCreateFailure,removeStagingDirOrThrow}=env;"+
    decl(fsio,"writeFileAtomic").getText().replace(/^export /,"")+";return writeFileAtomic}","make");
};

module.exports.localWriter = function localWriter({load,decl,tree,backend}) {
  const code=(source,names)=>names.map(name=>decl(source,name).getText()).join("\n");
  return load("function classes(env){const {probe,FsError,writeFileAtomic,readTextForDiff,normalizeLineEndings,writableRoots,isPathUnder}=env;"+
  "class Local{"+code(tree,["withLock","withLocks","writeTarget","writeText"])+"}\nclass Sandboxed extends Local{"+
  code(backend,["checkedTarget","writeText"])+"} return Sandboxed}","classes");
};
