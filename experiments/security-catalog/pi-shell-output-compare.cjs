// The stock tool and its accumulator run in the pinned Pi dispatcher. Replace
// command output, the RNG, stream events and filesystem calls with local recorders.
const assert = require("node:assert/strict");
const {EventEmitter} = require("node:events");
const fs = require("node:fs");
const path = require("node:path");

module.exports = async function compare({file,load,declarations,loop,env,out,bashSchema}) {
  const tools = n => file("coding-agent/src/core/tools/"+n+".ts");
  const bash = tools("bash"), ps = tools("powershell"), accumulator = tools("output-accumulator");
  const files = file("coding-agent/src/utils/output-files.ts");
  const trunc = tools("truncate");
  const limits = {DEFAULT_MAX_BYTES:8, DEFAULT_MAX_LINES:2};
  const truncateTail = load(declarations(trunc,["splitLinesForCounting","truncateStringToBytesFromEnd","truncateTail"]),
    "truncateTail",limits);
  const lines = ["import PiShellOutput","open HarnessSecurity PiShellOutput PiInvocation",
    'private def joinPath (d n : String) := d ++ "/" ++ n',
    'private def hostSite : Site := ⟨"/fixture-temp",#v[0,15,16,31,32,127,128,255]⟩',
    'private def session : PiStockSession.Session := ⟨"/fixture-session",fun _ => 0,fun _ => 0⟩',
    'private def cfg := PiStockSession.builtinConfig'];
  let cases = 0;
  for (const route of ["serial","parallel","nested"]) for (const dialect of ["bash","powershell"]) {
    for (const trial of ["threshold","stockThreshold","stockOver","lines","large","utf8","collision","writeError","openReadError",
      "lateError","noExit","backendError","blocked","inactive","badArgs"]) {
      const effects=[], events=[];
      const stock=trial.startsWith("stock");
      const activeLimits=stock?{DEFAULT_MAX_BYTES:51200,DEFAULT_MAX_LINES:2000}:limits;
      const nonce=Buffer.from([0,15,16,31,32,127,128,255]);
      const filename="/fixture-temp/pi-"+dialect+"-"+nonce.toString("hex")+".log";
      const q=JSON.stringify;
      let stream, bytes=[], ran=false, fullRead=0;
      const outputFile = load(declarations(files,["OUTPUT_FILE_MODE","createOutputFilePath","createOutputFileStream"]),
        "createOutputFileStream",{join:path.posix.join,tmpdir:()=>"/fixture-temp",randomBytes:n=>(assert.equal(n,8),nonce),
          createWriteStream(p,opts) {
            effects.push(".create "+q(p)+" "+q(opts.flags)+" "+opts.mode);
            assert.equal(p,filename);
            stream=Object.assign(new EventEmitter(),{destroyed:false,writable:true,write:b=>bytes.push(Buffer.from(b)),
              end(){this.writable=false;this.emit("close");}});
            return stream;
          },
          rm:async(p,opts)=>{effects.push(".remove "+q(p)+" "+opts.force);assert.equal(p,filename);}
        });
      const Acc=load(declarations(accumulator,["byteLength","OutputAccumulator"]),"OutputAccumulator",{
        ...activeLimits,createOutputFileStream:outputFile,truncateTail,
        open:async(p,flags)=>{
          effects.push(".read "+q(p)+" "+q(flags));assert.equal(p,filename);
          if(trial==="openReadError")throw Error("fixture read");
          const all=Buffer.concat(bytes);fullRead++;
          return {stat:async()=>({size:all.length}),readFile:async()=>all,close:async()=>{},
            read:async(dst,offset,count,pos)=>all.copy(dst,offset,pos,pos+count)};
        }
      });
      const operations={exec:async(command,_cwd,{onData})=>{
        assert.equal(command,"fixture");ran=true;
        const data=stock?[Buffer.alloc(51200+Number(trial==="stockOver"),65)]:trial==="threshold"?[Buffer.from("12345678")]: trial==="lines"?[Buffer.from("a\nb\nc")]:
          trial==="utf8"?[Buffer.from([0xe2]),Buffer.from([0x82,0xac]),Buffer.from("abcdef")]:
          [Buffer.from("one"),Buffer.from("23456789")];
        let raw=0,txt="";
        const decoder=new TextDecoder();
        for(const b of data){
          raw+=b.length;txt+=decoder.decode(b,{stream:true});
          const count=txt===""?0:txt.split("\n").length-Number(txt.endsWith("\n"));
          events.push(".ensure (.buffered "+[raw,Buffer.byteLength(txt),count,activeLimits.DEFAULT_MAX_BYTES,activeLimits.DEFAULT_MAX_LINES].join(" ")+") hostSite true");
          onData(b);
        }
        if(stream){
          if(trial!=="collision"){events.push(".opened");stream.emit("open");}
          if(["collision","writeError","lateError"].includes(trial)){
            const emit=()=>{events.push(".error");stream.emit("error",Error("fixture stream"));};
            if(trial==="lateError"){
              const end=stream.end;stream.end=function(){emit();return end.call(this);};
            } else {emit();emit();}
          }
        }
        if(trial==="backendError")throw Error("fixture backend");
        return {exitCode:trial==="noExit"?null:0};
      }};
      const makeShell=load(declarations(bash,["resolveSpawnContext","outputFileDetails","createShellToolDefinition"]),
        "createShellToolDefinition",{bashSchema,bashOutputSchema:{},...limits,BASH_UPDATE_THROTTLE_MS:1,
          STRUCTURED_OUTPUT_MAX_BYTES:6,getShellEnv:()=>({}),OutputAccumulator:Acc,createShellRenderers:()=>({}),formatSize:String});
      const make= dialect==="bash"?
        load(declarations(bash,["bashToolConfig","createBashToolDefinition"]),"createBashToolDefinition",{
          createShellToolDefinition:makeShell,bashToolSystemPromptContribution:{}}):
        load(declarations(ps,["powershellToolConfig","createPowerShellToolDefinition"]),"createPowerShellToolDefinition",{
          createShellToolDefinition:makeShell,powershellToolSystemPromptContribution:{}});
      const {s}=env([make("/fixture-session",{operations})],[]);
      const wanted=trial==="inactive"?[]:[dialect];
      s._applyToolLoadout(wanted);
      s._extensionRunner.createToolContext=()=>({cwd:"/fixture-session",
        sessionManager:{getSessionId:()=>"fixture",getSessionFile:()=>undefined}});
      delete s._beforeToolCall;
      s._extensionRunner.hasHandlers=type=>type==="tool_call";
      s._extensionRunner.emitToolCall=async()=>({block:trial==="blocked"});
      s._installAgentToolHooks();
      const args={command:trial==="badArgs"?17:"fixture"};
      const ctl=new AbortController();
      if(route==="nested") await s._executeNestedToolCall("parent",dialect,args,{signal:ctl.signal});
      else {
        s.agent.state.model={api:"fixture-local"};
        s.sessionManager={buildSessionProjection:()=>({messages:[]})};
        s._installAgentRequestProjection();
        const request=await s.agent.prepareRequest({context:{tools:[],messages:[]}});
        await loop.executeToolCalls(request.context,{content:[{type:"toolCall",name:dialect,arguments:args,id:"occ"}]},
          {toolExecution:route==="serial"?"sequential":"parallel",beforeToolCall:s.agent.beforeToolCall},ctl.signal,async()=>{});
      }
      const admitted=!["blocked","inactive","badArgs"].includes(trial);
      assert.equal(ran,admitted,route+"/"+dialect+"/"+trial);
      const spilled=ran&&!["threshold","stockThreshold"].includes(trial);
      const removes=Number(["writeError","lateError"].includes(trial));
      const reads=Number(spilled && !["collision","writeError","lateError","backendError","noExit"].includes(trial));
      assert.equal(effects.length,Number(spilled)+removes+reads,trial+" "+effects);
      assert.equal(fullRead,Number(reads===1&&trial!=="openReadError"));
      if(!["backendError","noExit"].includes(trial)) events.push(".readFull");
      // For rejected calls supply a nonempty hypothetical output history to
      // the Lean dispatcher. The source recorder must still remain empty.
      if(!admitted) events.unshift(".ensure (.buffered 20 20 1 8 2) hostSite true");
      const origin=route==="nested"?".nested ":"(.model ."+route+" [] ";
      const names="["+wanted.map(q).join(",")+"]";
      const selector=route==="nested"?"("+origin+names+")":origin+names+")";
      const gates="⟨false,true,true,false,"+(trial==="blocked")+",false⟩";
      const codec="⟨fun _ v => some v,"+(trial==="badArgs"?"fun _ _ => none":"fun _ v => some v")+"⟩";
      lines.push("#guard issued cfg session [] "+selector+" ⟨"+q(dialect)+",0,\"occ\"⟩ "+gates+" "+codec+
        " true ."+dialect+" joinPath (fun _ => ["+events.join(",")+"]) == ["+effects.join(",")+"]");
      cases++;
    }
  }
  fs.writeFileSync(path.join(out,"PiShellOutputObservations.lean"),lines.join("\n")+"\n");
  console.log(cases+" Pi shell-output dispatch comparisons");
};
