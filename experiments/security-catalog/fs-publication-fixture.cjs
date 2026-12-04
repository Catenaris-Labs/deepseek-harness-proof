// Keep the actual staging and publication control flow while allowing callers
// to supply in-memory implementations of the Node filesystem boundary.
module.exports = function publicationFixture({load,decl,fsio}) {
  return load("function make(env){const {throwIfAborted,mkdir,dirname,join,basename,chmod,open,randomUUID,"+
    "copyFileDaclWin32,replaceFileWin32,link,lstat,rm,rename,isENOENT,isAbortError,writeIoError,removeStagingDirOrThrow}=env;"+
    decl(fsio,"writeFileAtomic").getText().replace(/^export /,"")+";return writeFileAtomic}","make");
};
