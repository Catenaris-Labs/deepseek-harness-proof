const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {fileURLToPath} = require("node:url");

module.exports = async function compare({compiler,pi,out,file,load,declarations,loop,env}) {
  require("./extract-pi-stock-write.cjs")(compiler,pi,out);
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  const root = fs.mkdtempSync(path.resolve(out,"pi-write-"));
  const cwd = path.join(root,"project"), home = path.join(root,"home");
  const paths = file("coding-agent/src/utils/paths.ts");
  const normalize = load(declarations(paths,["UNICODE_SPACES","normalizeWindowsShellPath","normalizePath","resolvePath"]),
    "resolvePath",{process,homedir:()=>home,join:path.join,isAbsolute:path.isAbsolute,nodeResolvePath:path.resolve,fileURLToPath});
  const toolFile = n => file("coding-agent/src/core/tools/" + n + ".ts");
  const resolveToCwd = load(declarations(toolFile("path-utils"),["resolveToCwd"]),"resolveToCwd",{resolvePath:normalize});
  const source = (tree,name,bindings) => load(tree.statements.filter(s=>!ts.isImportDeclaration(s)).map(s=>s.getText()).join("\n"),name,bindings);
  const compact = v => typeof v === "string" ? v.replaceAll(root,"/work") : v;
  const str = x => JSON.stringify(compact(x));
  const arr = xs => "[" + xs.join(",") + "]";
  const defs = ["import PiWriteQueue","import PiWriteLookup","open HarnessSecurity PiStockWrite PiInvocation",
    'private def cfg : Config := ⟨fun _ => false,false,fun _ => true,false,fun _ => false,fun _ => "direct"⟩',
    'private def paths : Paths := ⟨false,"/work/home",id,(fun a b => a ++ "/" ++ b),',
    '  (fun u => if u == "file:///work/url.txt" then some "/work/url.txt" else none),',
    '  (fun s => s.startsWith "/"),(fun xs => String.intercalate "/" xs),',
    '  (fun s => String.intercalate "/" ((s.splitOn "/").dropLast))⟩'];
  let checks=0;
  const guard=(term,expected)=>{defs.push("#guard (" + term + ") == " + expected);checks++;};
  const cases=[
    {},{path:"@spaced\u202fname.txt",ctx:"other"},{path:"~/home-note.txt"},{path:"file://URL"},
    {path:"absolute"},{existing:true},{path:"relative.txt",rewrite:true},{badArgs:true},
    {inactive:true},{deny:true},{initialAbort:true},{cancel:"key"},{cancel:"mkdir"},{cancel:"write"},
    {fail:"key"},{fail:"mkdir"},{fail:"write"},{keyError:"ENOTDIR"},{path:"file://bad%"},
    {content:""},{content:"two lines\n中文🙂"}
  ];
  try {
    const trials = [...cases, ...cases.map(opt => ({...opt, nested:true})), {nested:true, deactivate:true}];
    for (const [i,opt] of trials.entries()) {
      const directory=opt.ctx ? path.join(root,opt.ctx) : cwd;
      const spelling=opt.path==="absolute"?path.join(root,"abs.txt"):opt.path==="file://URL"?"file://"+path.join(root,"url.txt"):
        opt.path??("case"+i+".txt");
      const content=opt.content??("payload "+i);
      const ctl=new AbortController();
      const requests=[];
      let keyReply=null;
      const lookups=[];
      const rawPath=opt.rewrite?"raw.txt":spelling;
      if(opt.existing){
        await fs.promises.mkdir(directory,{recursive:true});
        await fs.promises.writeFile(path.join(directory,spelling),"previous");
      }
      const withFileMutationQueue=source(toolFile("file-mutation-queue"),"withFileMutationQueue",{
        resolve:path.resolve,realpath:async p=>{
          lookups.push(p);
          if(opt.cancel==="key")ctl.abort();
          try{
            if(opt.fail==="key" || opt.keyError)throw Object.assign(Error("fixture key"),{code:opt.keyError??"EIO"});
            const key=await fs.promises.realpath(p);
            keyReply=".canonical "+str(key);return key;
          }catch(e){keyReply=".failed true true true "+str(e.code);throw e;}
        }
      });
      const make=source(toolFile("write"),"createWriteToolDefinition",{
        Type:{Object:properties=>({type:"object",properties,required:Object.keys(properties)}),String:props=>({type:"string",...props})},
        writeRenderers:{},DEFAULT_MAX_BYTES:0,dirname:path.dirname,resolveToCwd,withFileMutationQueue,
        fsMkdir:async(p,o)=>{
          requests.push(".mkdir "+str(p));assert.deepEqual(o,{recursive:true});
          if(opt.fail==="mkdir")throw Error("fixture mkdir");
          await fs.promises.mkdir(p,o);
          if(opt.cancel==="mkdir")ctl.abort();
        },
        fsWriteFile:async(p,data,encoding)=>{
          requests.push(".write "+str(p)+" "+str(data)+" "+str(encoding));
          if(opt.fail==="write")throw Error("fixture write");
          await fs.promises.writeFile(p,data,encoding);
          assert.deepEqual(await fs.promises.readFile(p),Buffer.from(data,encoding));
          if(opt.cancel==="write")ctl.abort();
        }
      });
      const definition=make(cwd);
      const {s}=env([definition],[]);
      const tools=s._applyToolLoadout(opt.inactive?[]:["write"]);
      s._extensionRunner.createToolContext=()=>({cwd:opt.ctx?directory:""});
      const input={path:rawPath,content:opt.badArgs?{}:content};
      const beforeToolCall=async({args})=>{if(opt.rewrite)args.path=spelling;return {block:!!opt.deny};};
      s._beforeToolCall=beforeToolCall;
      let removedAtStart=false;
      if(opt.deactivate){
        const emit=s._extensionRunner.emit;
        s._extensionRunner.emit=async event=>{
          await emit(event);
          if(event.type==="tool_execution_start"){
            assert.equal(event.toolCallId,"parent/1");
            s.setActiveToolsByName([]);
            removedAtStart=true;
          }
        };
      }
      if(opt.initialAbort)ctl.abort();
      const outcome=opt.nested
        ? await s._executeNestedToolCall("parent","write",input,{signal:ctl.signal})
        : await loop.runToolCall({type:"toolCall",name:"write",id:"w",arguments:input},
          {assistantMessage:{role:"assistant",content:[]},context:{tools,messages:[]},tools,signal:ctl.signal,beforeToolCall});
      // A nested request uses the current callable list even if an earlier
      // model loadout still holds the writer.
      if(opt.deactivate){
        assert.ok(removedAtStart);
        assert.ok(tools.some(t=>t.name==="write"));
        assert.equal(outcome.isError,true);
        assert.deepEqual(requests,[]);
      }
      const gate="⟨"+[!!opt.initialAbort,true,true,false,!!opt.deny,false].join(",")+"⟩";
      const supplied="⟨"+str(spelling)+","+str(content)+"⟩";
      const polls=["key","mkdir","write"].map((v,i)=>opt.cancel===v?i:undefined).filter(v=>v!==undefined);
      const io="⟨("+(polls.length?"fun i => decide (i ≥ "+polls[0]+")":"fun _ => false")+"),"+(opt.fail!=="mkdir")+","+(opt.fail!=="write")+"⟩";
      const name="trial"+i;
      const active=opt.inactive || opt.deactivate ? "[]" : '["write"]';
      const dispatch=opt.nested ? 'nestedDispatched cfg [⟨"write",1,1⟩] '+active
        : 'dispatched cfg [⟨"write",1,1⟩] [] '+active+" .direct";
      defs.push("private def "+name+" : Result := "+dispatch+' ⟨"write",0,'+str(opt.nested?"parent/1":"w")+'⟩ '+
        gate+" ⟨fun _ x => some x,fun _ _ => "+(opt.badArgs?"none":"some 1")+"⟩ true 1"+
        " (fun _ => "+supplied+") paths "+str(cwd)+" "+str(opt.ctx?directory:"")+" (fun _ => "+(keyReply??".failed false false false \"\"")+
        ") (fun _ => true) "+io);
      assert.ok(lookups.length<=1);
      const origin=opt.nested?".nested "+active:".model .direct [] "+active;
      const list="(PiStockRead.sourceTools cfg [⟨\"write\",1,1⟩] ("+origin+"))";
      guard("PiWriteLookup.lookup "+list+".1 "+list+".2 ⟨\"write\",0,"+str(opt.nested?"parent/1":"w")+"⟩ "+
        gate+" ⟨fun _ x => some x,fun _ _ => "+(opt.badArgs?"none":"some 1")+"⟩ true true 1 "+
        "(fun _ => "+supplied+") paths "+str(cwd)+" "+str(opt.ctx?directory:""),
        lookups.length?"(some "+str(lookups[0])+")":"none");
      guard(name+".requests",arr(requests));
      guard(name+".ack",outcome.isError?"none":"(some "+str(outcome.result.content[0].text)+")");
    }
    const lookupCases = [
      {value:"/registered", reply:'.canonical "/registered"'},
      {error:{code:"ENOENT"}, reply:'.failed true true true "ENOENT"'},
      {error:{code:"ENOTDIR"}, reply:'.failed true true true "ENOTDIR"'},
      {error:{code:"EIO"}, reply:'.failed true true true "EIO"'},
      {error:{}, reply:'.failed true true false ""'},
      {error:null, reply:'.failed true false false ""'},
      {error:"rejected", reply:'.failed false true false ""'}
    ];
    for(const sample of lookupCases){
      const pathsAsked=[];
      const actual=source(toolFile("file-mutation-queue"),"getMutationQueueKey",{
        resolve:p=>"/cwd/"+p,
        realpath:async p=>{
          pathsAsked.push(p);
          if ("error" in sample) throw sample.error;
          return sample.value;
        }
      });
      let result;
      try { result=await actual("note"); } catch (e) { assert.equal(e,sample.error); }
      assert.equal(pathsAsked.length,1);
      guard('PiWriteKeyProgram.getKey (fun p => "/cwd/" ++ p) (fun _ => '+sample.reply+') "note"',
        "("+str(pathsAsked[0])+", "+(result===undefined?"none":"some "+str(result))+")");
    }
    // Observe the precise arguments passed to Node's resolver. Drive and URI
    // conversion here are host operations, independent of their destination.
    for(const windows of [false,true]){
      const platform=windows?"win32":"linux";
      const host=windows?path.win32:path.posix;
      const join=(a,b)=>a+"~join~"+b;
      const filename=url=>{if(url==="file://local")return "converted"; throw Error("invalid fixture URL");};
      const fn=load(declarations(paths,["UNICODE_SPACES","normalizeWindowsShellPath","normalizePath","resolvePath"]),"resolvePath",{
        process:{platform},homedir:()=>"HOME",join,isAbsolute:s=>host.isAbsolute(s),nodeResolvePath:(...xs)=>xs.join("|"),fileURLToPath:filename
      });
      const toolResolve=load(declarations(toolFile("path-utils"),["resolveToCwd"]),"resolveToCwd",{resolvePath:fn});
      const n="pathModel"+(windows?"Windows":"Posix");
      defs.push("private def "+n+" : Paths := {paths with",
        "  windows := "+windows,'  home := "HOME"',
        '  joinHome := fun a b => a ++ "~join~" ++ b',
        '  fileURL := fun u => if u == "file://local" then some "converted" else none',
        '  isAbsolute := fun s => s.startsWith "/"', '  resolve := String.intercalate "|"}');
      for(const base of ["~/ctx","@retained","~\\ctx"])for(const input of ["~","~/a","~\\a","@@file","/notes",
        "a\u00a0b\u2003c\u205fd\u3000e","file://local","file://invalid"]){
        let result;
        try{result=toolResolve(input,base);}catch{/* rejected URL */}
        const expr="target "+n+' "fallback" '+str(base)+" ⟨"+str(input)+',""⟩';
        guard(expr,result===undefined?"none":"(some "+str(result)+")");
      }
    }
    // The queue fallback uses the error's shape, not only its printable code.
    const miss=load(declarations(toolFile("file-mutation-queue"),["isMissingPathError"]),"isMissingPathError");
    for(const e of [undefined,null,"ENOENT",{}, {code:"ENOENT"},{code:"ENOTDIR"},{code:"EACCES"}]){
      const obj=typeof e==="object", present=e!==null, has=!!e && obj && "code" in e;
      const r="(.failed "+obj+" "+present+" "+has+" "+str(has?e.code:"")+")";
      guard('(queueKey "dest" '+r+').isSome',String(miss(e)));
    }
    // Register on two keys. The first two spellings resolve to the same key.
    // Only release promises we own. A rejected callback must release its successor.
    const queue = source(toolFile("file-mutation-queue"),"withFileMutationQueue",{
      resolve:path.resolve,realpath:async p=>p.endsWith("separate")?"key-b":"key-a"
    });
    const histories=[[],[]], slots=[[],[]];
    const jobs=[], started=new Set();
    function enqueue(name,key,fail=false) {
      const id=jobs.length, gate=Promise.withResolvers();
      const slot=slots[key].length;
      slots[key].push(id);
      histories[key].unshift(".enqueue");
      const finished=queue(path.join(root,name),async()=>{
        started.add(id);
        await gate.promise;
        if(fail)throw new Error("fixture callback rejection");
      }).then(()=>true,()=>false);
      jobs.push({gate,finished,key,slot,fail});
      return id;
    }
    async function release(id) {
      const job=jobs[id];
      assert.ok(started.has(id));
      job.gate.resolve();
      assert.equal(await job.finished,!job.fail);
      histories[job.key].unshift(".finish "+job.slot);
    }
    async function observeQueue() {
      await new Promise(resolve=>setImmediate(resolve));
      for(const [key,ids] of slots.entries()){
        const term="PiWriteQueue.history "+arr(histories[key]);
        for(const [i,id] of ids.entries())guard("PiWriteQueue.ready ("+term+") "+i,String(started.has(id)));
      }
    }
    const first=enqueue("first",0,true);
    const second=enqueue("other-spelling",0);
    const separate=enqueue("separate",1);
    await observeQueue();
    await release(separate);
    const third=enqueue("first",0);
    await observeQueue();
    await release(first);
    await observeQueue();
    await release(second);
    await observeQueue();
    await release(third);
    const fourth=enqueue("other-spelling",0);
    await observeQueue();
    await release(fourth);
    await observeQueue();
    fs.writeFileSync(path.join(out,"PiStockWriteObservations.lean"),defs.join("\n")+"\n");
    console.log("Pi stock write source and file observations:",checks);
  } finally {
    fs.rmSync(root,{recursive:true,force:true});
  }
};
