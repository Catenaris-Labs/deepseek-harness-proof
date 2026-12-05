// Keep platform-specific grants/profiles in DSH. Only filesystem facts and
// external launcher/ACL service results are supplied by the fixture.
const path=require("node:path");
module.exports=function fixture(compiler,dsh) {
  const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const roots=file("sandbox/sandbox/src/roots.ts"), profiles=file("sandbox/sandbox-local/src/profiles.ts");
  const provider=file("sandbox/sandbox-local/src/index.ts");
  const values=(tree,names,env)=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
  return function make(options) {
    const current=()=>options();
    const canonical=p=>p==="/work"?"/physical-work":p;
    const temp=()=>"/tmp/fixture-home";
    const fs=values(roots,["additionalRoot","canonicalPath","workspaceWritableRoots","writableRoots"],{
      realpathSync:{native(p){if(p==="/missing")throw Error("directory unavailable");return canonical(p);}},
      statSync:()=>({isDirectory:()=>true}),relative:path.posix.relative,tmpdir:temp,SandboxInvalidRootError:class extends Error {}
    });
    const argv=values(profiles,["bwrapProfileArgs","landlockProfileArgs","sbplString","seatbeltProfileArgs"],{
      ...fs,landlockGrantArgs:({readOnly,readWrite})=>["fixture-read",...readOnly,"fixture-write",...readWrite]
    });
    const Runner=methods(provider,["runnerArgv","windowsAclRunnerArgv","seatbeltExec","landlockLauncher"],{
      ...argv,tmpdir:temp,workspaceWriteSid:root=>"ws:"+root
    });
    const runner=Object.assign(new Runner(),{internals:{landlockLauncher:"fixture-landlock"},
      windowsAclRunnerInvocation:()=>["fixture-node","fixture-acl"],
      materializeAclGrant(session,root){
        if(current().badGrant)throw Error("fixture grant unavailable");
        return {dir:"private:"+session,writeSid:"sid:"+root+":"+session};
      }
    });
    return {prefix:(backend,p)=>runner.runnerArgv(backend,p),canonical:fs.canonicalPath};
  };
};
