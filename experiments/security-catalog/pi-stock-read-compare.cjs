const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {fileURLToPath} = require("node:url");

module.exports = async function compare({compiler,pi,out,file,load,declarations,loop,env}) {
  require("./extract-pi-stock-read.cjs")(compiler,pi,out);
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  const root=fs.mkdtempSync(path.resolve(out,"pi-read-"));
  const str=s=>JSON.stringify(s.replaceAll(root,"/work"));
  const list=terms=>"["+terms.join(",")+"]";
  const term=(tag,...fields)=>"."+tag+(fields.length?" "+fields.join(" "):"");
  const source=(tree,name,bindings)=>load(tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText().replace(/^export\s+/,"")).join("\n"),name,bindings);
  const tool=n=>file("coding-agent/src/core/tools/"+n+".ts");
  const paths=file("coding-agent/src/utils/paths.ts");
  const resolvePath=load(declarations(paths,["UNICODE_SPACES","normalizeWindowsShellPath","normalizePath","resolvePath"]),
    "resolvePath",{process,homedir:()=>root,join:path.join,isAbsolute:path.isAbsolute,nodeResolvePath:path.resolve,fileURLToPath});
  const resolveWith=access=>source(tool("path-utils"),"resolveReadPathAsync",{resolvePath,access,constants:fs.constants});
  const truncate=source(tool("truncate"),"({DEFAULT_MAX_BYTES,DEFAULT_MAX_LINES,formatSize,truncateHead})",{});
  const mime=file("coding-agent/src/utils/mime.ts");
  const defs=["import PiStockRead","open HarnessSecurity PiStockRead PiInvocation",
    'private def cfg : Config := ⟨fun _ => false,false,fun _ => true,false,fun _ => false,fun _ => "direct"⟩',
    'private def platform : PiStockWrite.Paths := ⟨false,"/work",id,(fun a b => a ++ "/" ++ b),(fun _ => none),',
    '  (fun s => s.startsWith "/"),String.intercalate "/",fun _ => ""⟩',
    'private def nfd (s : String) := s.replace "é" "é"',
    'private def classifier (bs : List UInt8) := bs.take 3 == [255,216,255]',
    'private def fixtureEnv (hits : List Bool) (d : Device) : Env := ⟨nfd,fun q => hits[q.2]?.getD false,fun _ => d,classifier⟩'];
  let checks=0;
  function guard(expr,value){defs.push("#guard ("+expr+") == "+value);checks++;}
  const scenarios=[{}, {fraction:true},{image:true},{empty:true},{zeroStat:true},{irregular:true},{limit:0},{offset:2,limit:1},{limit:-1},{limit:1.5},
    {variant:"curly"},{variant:"time"},{variant:"nfd"},{variant:"both"},{missing:true},{lookupRace:true},
    {nested:true},{nested:true,deny:true},{inactive:true},{invalid:true},{coerce:true},{rewrite:true},{initialAbort:true},
    ...["access","mimeOpen","header","mimeClose","textOpen","stat","textStream","textClose","whole"].map(fail=>({fail,fraction:fail==="whole"})),
    {cancel:"resolve"},{cancel:"access"}];
  try {
    // Vary the reply at each await independently, including repeated names.
    for(const [spelling,count] of [["a 9 aM. d'écran PM..txt",32],["it's plain.txt",8]]){
      for(let mask=0;mask<count;mask++){
        const queried=[],hits=Array.from({length:5},(_,i)=>!!(mask & (1<<i)));
        const resolver=resolveWith(async(p,mode)=>{
          assert.equal(mode,fs.constants.F_OK);
          const idx=queried.push(p)-1;
          if(!hits[idx])throw Error("fixture absent");
        });
        const chosen=await resolver(spelling,root), base=path.join(root,spelling);
        const expr="selected (fixtureEnv "+list(hits)+' ⟨false,true,false,none,none,false,none,none⟩) '+str(base);
        guard("("+expr+").1.map Prod.fst",list(queried.map(str)));
        guard("("+expr+").2",str(chosen));
      }
    }
    for(const [i,options] of scenarios.entries()){
      const cwd=path.join(root,String(i));await fs.promises.mkdir(cwd);
      const spelling=options.coerce?"7":options.variant?"Capture d'écran 9 pm.txt":"data.txt";
      const transform={curly:s=>s.replaceAll("'","’"),time:s=>s.replace(" pm.","\u202fpm."),nfd:s=>s.normalize("NFD"),
        both:s=>s.normalize("NFD").replaceAll("'","’")};
      const physical=path.join(cwd,options.variant?transform[options.variant](spelling):spelling);
      const bytes=options.image?Buffer.from([255,216,255,225]):Buffer.from(options.empty?"":"first\nsecond\n","utf8");
      if(!options.missing)await fs.promises.writeFile(physical,bytes);
      const trace=[],hits=[],ctl=new AbortController();
      const add=(op,...args)=>trace.push(term(op,...args));
      const fail=stage=>{if(options.fail===stage)throw new Error("fixture "+stage);};
      const resolver=resolveWith(async(p,mode)=>{
        assert.equal(mode,fs.constants.F_OK);add("probe",str(p));
        try {
          if(options.lookupRace)throw Error("unavailable at probe");
          await fs.promises.access(p,mode);hits.push(true);
        } catch(e){hits.push(false);throw e;}
      });
      let readable=false,sniffHandle,header,sniffClosed=false,textHandle,stat;
      const sniff=source(mime,"detectSupportedImageMimeTypeFromFile",{open:async(p,mode)=>{
        add("openHeader",str(p));assert.equal(mode,"r");fail("mimeOpen");
        const handle=await fs.promises.open(p,mode);sniffHandle=1;
        return {read:async(buf,off,len,pos)=>{
          add("header","1",String(pos),String(len));assert.equal(off,0);fail("header");
          const r=await handle.read(buf,off,len,pos);header=Array.from(buf.subarray(0,r.bytesRead));return r;
        },close:async()=>{add("close","1");await handle.close();fail("mimeClose");sniffClosed=true;}};
      }});
      const type={String:o=>({type:"string",...o}),Number:o=>({type:"number",...o}),Literal:value=>({const:value}),
        Optional:o=>({...o,optional:true}),Union:xs=>({anyOf:xs}),Object:properties=>({type:"object",properties,
          required:Object.keys(properties).filter(k=>!properties[k].optional)})};
      const make=source(tool("read"),"createReadToolDefinition",{...truncate,Type:type,readRenderers:{},constants:fs.constants,TextDecoder,
        processImage:async()=>({ok:false,message:"fixture image codec boundary"}),
        resolveReadPathAsync:async(...args)=>{const p=await resolver(...args);if(options.cancel==="resolve")ctl.abort();return p;},
        fsAccess:async(p,mode)=>{add("readable",str(p));assert.equal(mode,fs.constants.R_OK);fail("access");
          await fs.promises.access(p,mode);readable=true;if(options.cancel==="access")ctl.abort();},
        detectSupportedImageMimeTypeFromFile:sniff,
        fsReadFile:async p=>{add("whole",str(p));fail("whole");return fs.promises.readFile(p);},
        fsOpen:async(p,mode)=>{
          add("openText",str(p));assert.equal(mode,"r");fail("textOpen");
          const h=await fs.promises.open(p,mode);textHandle=2;
          return {stat:async()=>{add("stat","2");fail("stat");const meta=await h.stat();
            stat=[!options.irregular,options.zeroStat?0:meta.size];return {isFile:()=>stat[0],size:stat[1]};},
            createReadStream:opts=>{assert.equal(opts.autoClose,false);
              add("stream","2",opts.end===undefined?"none":"(some "+opts.end+")");fail("textStream");return h.createReadStream(opts);},
            close:async()=>{add("close","2");await h.close();fail("textClose");}};
        }});
      const {s}=env([make(cwd)],[]);
      const tools=s._applyToolLoadout(options.inactive?[]:["read"]);
      const args={...(options.invalid?{}:{path:options.coerce?7:options.rewrite?"initial.txt":spelling}),
        ...(options.fraction?{offset:1.5}:options.offset===undefined?{}:{offset:options.offset}),...(options.limit===undefined?{}:{limit:options.limit})};
      let hookVisited=false;
      const hook=async({args})=>{hookVisited=true;if(options.coerce)assert.equal(args.path,"7");if(options.rewrite)args.path=spelling;return {block:!!options.deny};};
      s._beforeToolCall=hook;s._afterToolCall=async()=>undefined;
      if(options.initialAbort)ctl.abort();
      const outcome=options.nested?await s._executeNestedToolCall("parent","read",args,{signal:ctl.signal}):
        await loop.runToolCall({type:"toolCall",id:"r",name:"read",arguments:args},
          {assistantMessage:{role:"assistant",content:[]},context:{tools,messages:[]},tools,signal:ctl.signal,beforeToolCall:hook});
      // Allow a canceled callback to complete its post-await checks.
      await new Promise(resolve=>setImmediate(resolve));
      if(Object.keys(options).length===0)assert.equal(outcome.result.content[0].text,"first\nsecond\n");
      if(options.invalid)assert.equal(hookVisited,false);
      if(options.coerce)assert.equal(hookVisited,true);
      const optional=(v,f=String)=>v===undefined?"none":"(some "+f(v)+")";
      const d="⟨"+[options.cancel==="resolve",readable,options.cancel==="access",optional(sniffHandle),
        optional(header,list),sniffClosed,optional(textHandle),optional(stat,x=>"("+x.join(",")+")")].join(",")+"⟩";
      const range="⟨"+[args.offset===undefined,Number.isInteger(args.offset),options.limit===undefined,Number.isInteger(options.limit),
        options.limit>=0].join(",")+"⟩";
      const active=options.inactive?"[]":'["read"]';
      const origin=options.nested?"(.nested "+active+")":"(.model .direct [] "+active+")";
      const expr="dispatched cfg [⟨\"read\",1,1⟩] "+origin+' ⟨"read",0,'+str(options.nested?"parent/1":"r")+'⟩ ⟨'+
        [!!options.initialAbort,true,true,false,!!options.deny,false].join(",")+
        "⟩ ⟨fun _ x => some x,fun _ _ => "+(options.invalid?"none":"some 1")+"⟩ true 1 (fun _ => ("+
        str(spelling)+","+range+")) platform (fixtureEnv "+list(hits)+" "+d+") "+str(cwd)+' "" '+!!options.initialAbort;
      guard(expr,list(trace));
    }
    fs.writeFileSync(path.join(out,"PiStockReadObservations.lean"),defs.join("\n")+"\n");
    console.log("Pi stock read path, permission and file observations:",checks);
  } finally {fs.rmSync(root,{recursive:true,force:true});}
};
