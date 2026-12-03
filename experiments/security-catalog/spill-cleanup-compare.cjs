// Run the pinned constructor, root discovery and sweep against an in-memory host.
// Every guard supplies the same initial tree to Lean and the observed Node calls.
const fs = require("node:fs");
const {join, dirname} = require("node:path").posix;
const [compiler, dsh, output] = process.argv.slice(2);
const {ts, only, decl} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, load, declarations} = require("./source-fixture.cjs")(compiler,dsh);
const cleanup = file("spill/spill-local/src/cleanup.ts");
const store = file("spill/spill-local/src/store.ts");
const local = file("spill/spill-local/src/index.ts");
const names = ["DEFAULT_ROOT_RE","SESSION_DIR_RE","warnSafely","isTrustedDirectory","rootIdentity",
  "hasProtectedAncestors","resolveRoot","unlinkIdempotent","sweepSessionDir","sweepSpillRoots",
  "discoverDefaultRootRecords","gatherSweepRoots"];
const prefix = decl(store,"DEFAULT_ROOT_PREFIX").initializer.text;
const isErrno = load(declarations(store,["isErrno"]),"isErrno");
const constructor = only(local,ts.isConstructorDeclaration).getText();
const body = ["runCleanup","gatherRoots","defaultRootsBase"].map(n=>decl(local,n).getText()).join("\n");
const code = "class Actual extends Base {"+constructor+"\n"+body+"}";
const sweepCode = declarations(cleanup,names);
const day = 86400000, now = day*45, cutoff = now - day*30;
const temp = "/tmp", root = join(temp,prefix+"Act001"), session = "session-0123456789af";
const quote = JSON.stringify;
const list = (xs,f) => "["+xs.map(f).join(",")+"]";
const opt = (x,f) => x == null ? "none" : "(some "+f(x)+")";
const out = ["import SpillCleanup","open HarnessSecurity.SpillCleanup"];
const dir = (extra={}) => ({kind:"dir",uid:501,mode:448,ino:2,time:0,...extra});
const leaf = (kind,time,extra={}) => ({...dir(),kind,time,...extra});
const stat = s => "(⟨."+s.kind+","+s.uid+","+s.mode+",\"1\","+quote(String(s.ino))+","+s.time*4+"⟩ : Stat)";
const bad = code => {throw Object.assign(new Error(code),{code});};
const read = (s) => s == null || s.error === "ENOENT" ? ".gone" : s.error ? ".failed" : "(.ok "+stat(s)+")";
const chain = (table,f,otherwise) => Object.entries(table).reduceRight((tail,[k,v])=>
  "if p = "+quote(k)+" then "+f(v)+" else "+tail,otherwise);
const statMethods = s => ({...s,dev:1,mtimeMs:s.time,isFile:()=>s.kind==="file",
  isDirectory:()=>s.kind==="dir",isSymbolicLink:()=>s.kind==="link"});
let index = 0;
async function observe(cfg) {
  const base = cfg.base ?? root;
  const path = join(base,cfg.session ?? session);
  const active = cfg.active ?? base;
  const tree = {"/":dir({uid:0,mode:493,ino:0}),[temp]:dir({uid:0,mode:1023,ino:1,...cfg.parent}),
    [base]:dir(cfg.root),[path]:dir({ino:3,...cfg.dir})};
  for (const [name,s] of Object.entries(cfg.files ?? {})) tree[join(path,name)] = s;
  if (cfg.outside) {
    const other = join(temp,"unrelated");
    tree[other] = dir({ino:9});
    tree[join(other,session)] = dir({ino:10});
    for (const [n,s] of Object.entries(cfg.outside)) tree[join(other,session,n)] = s;
  }
  if (cfg.alias) tree[active] = leaf("link",0,{target:base});
  const entries = p => Object.keys(tree).filter(k=>k!==p && dirname(k)===p).map(k=>k.slice(k.lastIndexOf("/")+1));
  const available = p => tree[p] && !tree[p].error ? tree[p] : null;
  function inspection(p) {
    const first = available(p), canonical = first?.target ?? p, s = available(canonical);
    let ancestry = [], child = canonical;
    while (child!==dirname(child)) {
      const parent = dirname(child);
      if (!available(parent) || !available(child)) {ancestry=null;break;}
      ancestry.push("⟨"+stat(tree[parent])+","+tree[child].uid+"⟩"); child=parent;
    }
    return "⟨"+opt(first,stat)+","+opt(s,v=>"("+quote(canonical)+","+stat(v)+")")+","+opt(ancestry,v=>list(v,x=>x))+"⟩";
  }
  function children(p) {
    if (!available(p) || tree[p].denyRead) return "none";
    const ds=entries(p).map(n=>{
      const d=join(p,n), v=tree[d], es=entries(d);
      const rows=es.map(name=>"⟨"+quote(name)+","+read(tree[join(d,name)])+"⟩");
      // For a requested session rmdir, report the scripted host outcome.
      // An injected unlink error keeps that child in the virtual directory.
      const removeOK = !v.removeError && !es.some(name=>tree[join(d,name)].unlinkError);
      return "⟨"+quote(n)+","+read(v)+","+opt(v.denyRead?null:rows,v=>list(v,x=>x))+","+removeOK+"⟩";
    });
    return "(some "+list(ds,x=>x)+")";
  }
  const inspections=Object.fromEntries([...new Set([...entries(temp).map(n=>join(temp,n)),active])].map(p=>[p,inspection(p)]));
  const directoryInput=children(base), tmpNames=entries(temp);
  const seen=[], deleted=new Set();
  const get=p=> {
    if (!tree[p] || deleted.has(p)) return bad("ENOENT");
    if (tree[p].error) return bad(tree[p].error);
    return tree[p];
  };
  const bindings={join,dirname,tmpdir:()=>temp,DEFAULT_ROOT_PREFIX:prefix,isErrno,
    process:{platform:cfg.platform??"linux",geteuid:cfg.unknownUid?undefined:()=>501},
    lstat:async p=>statMethods(get(p)),realpath:async p=>get(p).target??p,
    readdir:async p=>get(p).denyRead?bad("EACCES"):entries(p).filter(n=>!deleted.has(join(p,n))),
    unlink:async p=>{seen.push(["unlink",p]);const s=get(p);if(s.unlinkError)bad(s.unlinkError);deleted.add(p);},
    rmdir:async p=>{seen.push([p===base?"pruneRoot":"pruneSession",p]);const s=get(p);
      if(s.removeError)bad(s.removeError);
      if(entries(p).some(n=>!deleted.has(join(p,n)) && tree[join(p,n)].error!=="ENOENT"))bad("ENOTEMPTY");
      deleted.add(p);}};
  const f=load(sweepCode,"({gatherSweepRoots,sweepSpillRoots})",bindings);
  const Actual=load(code,"Actual",{...f,Base:class {constructor(ctx){this.ctx=ctx;}},Date:{now:()=>now},
    MS_PER_DAY:load(declarations(local,["MS_PER_DAY"]),"MS_PER_DAY"),resolve:p=>p,privateRoot:()=>active,tmpdir:()=>temp});
  const roots=await f.gatherSweepRoots(active,()=>{},temp);
  let dispose;
  const ctx={logger:{warn(){}},effect(fn){dispose=fn().next().value;}};
  new Actual(ctx,{cleanupPeriodDays:cfg.days??30,...(cfg.alias?{root:active}:{})});
  await dispose();
  const id="C"+(++index);
  out.push("namespace "+id,"private def host : Host := ⟨"+quote(bindings.process.platform)+","+
    (cfg.unknownUid?"none":"some 501")+",String.toLower⟩",
    "private def inspect (p : String) : Inspection := "+chain(inspections,x=>x,"⟨none,none,none⟩"),
    "private def kids (p : String) : Option (List Directory) := if p = "+quote(base)+" then "+directoryInput+" else none");
  const args="host "+quote(temp)+" "+list(tmpNames,quote)+" inspect (inspect "+quote(active)+")";
  out.push("#guard ((gather "+args+").map (fun r => (r.path,r.prune))) == "+
    list(roots,r=>"("+quote(r.path)+","+r.pruneWhenEmpty+")"),
    "#guard startup "+args+" inspect kids "+now+" "+(cfg.days??30)+" 4 == "+
    list(seen,([op,p])=>"."+op+" "+quote(p)),"end "+id);
  return seen;
}
async function main() {
  for (const delta of [-0.25,0,0.25]) for(const kind of ["file","dir","link","other"])
    await observe({files:{item:leaf(kind,cutoff+delta,{uid:777})}});
  const files={a:leaf("file",cutoff-1),b:leaf("file",cutoff),c:leaf("other",0)};
  for(const cfg of [{},{days:0},{root:{mode:466}},{root:{uid:700}},{parent:{mode:511}},
    {dir:{mode:466}},{dir:{uid:700}},{dir:{kind:"link"}},{dir:{denyRead:true}},
    {root:{denyRead:true}},{session:"session-backup"},{session:"session-0123456789aF"},
    {session:"session-0123456789af0"},{unknownUid:true,dir:{uid:700}},
    {active:"/configured",alias:true},{platform:"win32",dir:{uid:700}}])
    await observe({files,...cfg});
  for(const base of [root,join(temp,prefix+"bad"),join(temp,prefix+"ABC1234"),join(temp,prefix+"AbC123")])
    for(const cfg of [{},{dir:{removeError:"ENOTEMPTY"}},{dir:{error:"EACCES"}},
      {files:{gone:{error:"ENOENT"}}},{files:{failed:{error:"EACCES"}}},
      {files:{stale:leaf("file",0,{unlinkError:"EPERM"})}}])
      await observe({base,active:"/absent",...cfg});
  const control = await observe({files});
  for (const outside of [{}, {other:leaf("file",cutoff-1)}, {other:leaf("link",cutoff+1)}]) {
    const actual = await observe({files,outside});
    require("node:assert/strict").deepEqual(actual,control);
  }
  fs.writeFileSync(join(output,"SpillCleanupObservations.lean"),out.join("\n")+"\n");
  console.log("Spill cleanup: "+index+" virtual hosts, "+2*index+" source observations");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
