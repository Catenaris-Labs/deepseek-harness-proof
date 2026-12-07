const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const {runSlot}=require("./pty-launch-compare.cjs");
const image=file("fs/tool-fs/src/read-image.ts"), io=file("fs/fs-local/src/fsio.ts");
const names=["IMAGE_EXTENSIONS","PNG_SIGNATURE","JPEG_SIGNATURE","IMAGE_VALUE_SCHEMA","imageMediaTypeForPath",
  "matchesBytes","matchesAscii","sniffImageMediaType","assertImageCapableRoute","assertDeploymentAccepts",
  "saveFailure","saveFailureDetail","applyReadImageTool"];
const sessionResolveOptions=load(declarations(file("fs/tool-fs/src/session-cwd.ts"),["sessionResolveOptions"]),"sessionResolveOptions");
const resolveRegularReadTarget=load(declarations(file("fs/tool-fs/src/read-target.ts"),["resolveRegularReadTarget"]),
  "resolveRegularReadTarget",{sessionResolveOptions,FsError:Error});
const register=load(declarations(image,names),"applyReadImageTool",{defineTool:t=>t,extname:path.posix.extname,
  basename:path.posix.basename,ToolArgsError:Error,ToolContextUnavailableError:Error,ImageInputError:Error,
  AttachmentError:class extends Error{},resolveRegularReadTarget});
const q=JSON.stringify, list=xs=>"["+xs.join(",")+"]";
async function run(){
  const lines=["import ImageReadAuthority","open HarnessSecurity ImageReadAuthority",
    'private def question (answer : String) : Approval.Question := ⟨true,true,"ask",false,false,false,answer⟩',
    'private def stages (veto : Bool) : Approval.Stages := ⟨true,false,veto,false,false,false,true,false,true⟩'];
  let count=0,streams=0,saves=0;
  for(const mode of ["ok","wrongExt","noExt","blank","unsupportedMagic","wrongRoute","noStore","mimeVeto","sniffVeto",
    "badCwd","useDefault","missing","dir","nonRegularAtOpen","tooLarge","grown","readError","saveError","denied",
    "veto","asked","askDenied","zero","exact","headerRoute","mixedRoute","noModel","pngMagic","jpegMagic","webpMagic","messageCap"]){
    const trace=[];
    const signal=new AbortController().signal;
    const actor={id:"actor",session:{requestHeader:()=>mode==="headerRoute"?{config:{provider:"new",model:"new-model"}}:mode==="mixedRoute"?{config:{model:"new-model"}}:undefined},
      options:{provider:"old",model:mode==="noModel"?undefined:"old-model"}};
    const ext=["noExt","unsupportedMagic","sniffVeto","pngMagic","jpegMagic","webpMagic"].includes(mode)?"":mode==="wrongExt"?".txt":".PNG";
    const input=mode==="blank"?" ": "images/example"+ext;
    const dir=mode==="useDefault"?"/base":"/session",key="/physical/image";
    const display=path.posix.join(dir,input);
    const fileCap=mode==="exact"?6:mode==="webpMagic"?12:8, messageCap=mode==="zero"?0:mode==="messageCap"?4:mode==="webpMagic"?12:9;
    const threshold=Math.min(fileCap,messageCap);
    const data=mode==="pngMagic"?[137,80,78,71,13,10,26,10]:mode==="jpegMagic"?[255,216,255]:mode==="webpMagic"?Array.from(Buffer.from("RIFF1234WEBP")):mode==="unsupportedMagic"?[1,2]:mode==="grown"?Array(10).fill(1):mode==="zero"?[]:[71,73,70,56,57,97];
    const size=mode==="tooLarge"?10:mode==="grown"?0:data.length;
    const parts=[data.slice(0,2),data.slice(2)];
    const localRead=load(declarations(io,["statRegularFile","readWholeBytes"]),"readWholeBytes",{
      throwIfAborted:(s)=>{assert.strictEqual(s,signal);},FsError:Error,isAbortError:()=>false,fsErrorFromErrno:(_a,_p,e)=>e,
      stat:async p=>{assert.equal(p,key);return {size,isFile:()=>mode!=="nonRegularAtOpen"};},
      createReadStream(p,opts){
        assert.strictEqual(opts.signal,signal);trace.push(".stream "+q(p)+" "+opts.end+" 7");
        return {async *[Symbol.asyncIterator](){for(const chunk of parts)yield Buffer.from(chunk);if(mode==="readError")throw Error("fixture read");}};
      }});
    const Local=methods(file("fs/fs-local/src/index.ts"),["resolve","stat","readBytes","processPath"],{
      FsError:Error,expandHomePrefix:x=>x,resolveLocalTarget:async(c,p)=>{
        assert.equal(c,dir);assert.equal(p,input);return {displayPath:display,targetKey:key};
      },probe:async p=>{assert.equal(p,key);return mode==="missing"?null:{type:mode==="dir"?"directory":"file",size,version:1};},readWholeBytes:localRead});
    const local=Object.assign(new Local(),{config:{cwd:"/base"},internals:{}});
    const accepts=!(mode==="mimeVeto"||mode==="sniffVeto");
    const store={imageLimits:{mediaTypes:accepts?["image/png","image/gif","image/jpeg","image/webp"]:[],maxImageBytes:fileCap,maxMessageImageBytes:messageCap},
      async saveImage({data,mediaType,name}){
        trace.push(".save ⟨"+list(Array.from(data))+","+q(mediaType)+","+q(name)+"⟩");
        if(mode==="saveError")throw Error("fixture save");return {attachmentId:"blob",width:1,height:1,mediaType,bytes:data.length};
      }};
    const llm={async resolveModelInfo(provider,model,s){assert.strictEqual(s,signal);
      assert.deepEqual([provider,model],mode==="headerRoute"?["new","new-model"]:mode==="mixedRoute"?["old","new-model"]:["old","old-model"]);
      return {inputModalities:mode==="wrongRoute"?["text"]:["image"]};}};
    let tool;
    register({tools:{register:t=>{tool=t;}},get:k=>k==="llm"?llm:mode==="noStore"?undefined:store,
      workingDirectory:{ensure:async(a,s)=>{assert.strictEqual(a,actor);assert.strictEqual(s,signal);
        if(mode==="badCwd")throw Error("fixture cwd");return mode==="useDefault"?undefined:dir;}},fs:local,emit(){}});
    const gate=mode==="denied"?"deny":["asked","askDenied"].includes(mode)?"ask":"allow";
    const answer=mode==="askDenied"?"rejected":"allowed-once";
    await runSlot(tool,actor,signal,gate,answer,mode==="veto",{file_path:input});
    const open=!["wrongExt","blank","wrongRoute","noStore","mimeVeto","badCwd","missing","dir","nonRegularAtOpen",
      "tooLarge","denied","veto","askDenied","messageCap","noModel"].includes(mode);
    const saved=open&&!["grown","readError","unsupportedMagic","sniffVeto"].includes(mode);
    assert.equal(trace.length,Number(open)+Number(saved),mode+" "+trace); streams+=Number(open);saves+=Number(saved);
    const optDir=mode==="badCwd"?"none":mode==="useDefault"?"some none":"some (some "+q(dir)+")";
    const route="⟨"+(mode==="headerRoute"?'some "new"':"none")+","+ (["headerRoute","mixedRoute"].includes(mode)?'some "new-model"':"none")+',some "old",'+(mode==="noModel"?"none":'some "old-model"')+"⟩";
    const host="⟨"+(mode!=="noStore")+",fun _ => "+route+",fun _ _ _ => some ["+q(mode==="wrongRoute"?"text":"image")+"],fun _ _ => "+optDir+","+
      q("/base")+",fun _ => "+(mode!=="blank")+",fun _ => "+q(ext.toLowerCase())+",fun _ => "+accepts+
      ",fun _ _ _ => some ⟨"+q(key)+","+q(display)+"⟩,fun _ _ => "+(!["dir","missing"].includes(mode))+
      ",fun _ _ => "+(mode==="nonRegularAtOpen"?"none":"some "+size)+",fun _ _ _ => "+
      (mode==="readError"?"none":"some "+list(parts.map(list)))+",fun _ => "+q(path.posix.basename(display))+","+fileCap+","+messageCap+"⟩";
    lines.push('#guard fromSlot 1 2 3 4 0 [⟨"1","read_image"⟩] '+q(gate)+" (question "+q(answer)+") (stages "+
      (mode==="veto")+") (fun _ => ⟨"+q(input)+",7,true⟩) "+host+" == "+list(trace));
    count++;
  }
  fs.writeFileSync(path.join(out,"ImageReadObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" read_image comparisons, "+streams+" stream calls and "+saves+" attachment submissions");
}
module.exports = {register};
if (require.main === module) run().catch(e=>{console.error(e);process.exitCode=1;});
