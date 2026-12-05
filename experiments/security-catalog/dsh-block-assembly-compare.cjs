// Encode the delivered, JSON-snapshotted chunk. A JS Map indexes numbers using
// SameValueZero. String(index) also supplies the fallback call ID in the source.
const {wireText}=require("./restore-header-compare.cjs");
function chunkTerm(c,value){
  const index=wireText(String(c.index));
  switch(c.type){
    case "block-start": return ".part "+index+" (.start "+wireText(c.blockType)+")";
    case "block-end": return ".part "+index+" (.close "+value(c.block)+")";
    case "reasoning-delta": case "text-delta":
      return ".part "+index+" (.delta "+(c.type==="text-delta")+" "+wireText(c.text)+")";
    case "tool-call-delta": return ".part "+index+" (.call "+wireText(c.id)+" "+(c.name===undefined?"none":"(some "+wireText(c.name)+")")+" "+wireText(c.argumentsDelta)+")";
    case "usage": return ".usage "+value(c.usage);
    case "finish": return ".finish "+value(c.reason)+" "+value(c.replayState);
    default: throw Error("unexpected chunk: "+c.type);
  }
}
module.exports={chunkTerm};
if(require.main===module){
  const assert=require("node:assert/strict");
  const [compiler,dsh,out]=process.argv.slice(2);
  const native=require("./pinned-image-module.cjs")(compiler,dsh);
  const util=native("util/values/src/index.ts","assertNever,deepFreeze,snapshotJsonValue");
  const {BlockAssembler}=native("llm/llm/src/assembler.ts","BlockAssembler",{...util,brandString:s=>s});
  const {AssistantStreamAccumulator}=native("llm/llm/src/assistant-stream.ts","AssistantStreamAccumulator",{...util,BlockAssembler});
  const {oracle}=require("./oracle.cjs");
  const defs=["open DshBlockAssembly DshThinkingPrefix PiBody"];
  const observe=oracle(out,"DshAssemblyObservations","DshBlockAssembly",defs);
  const values=new Map();
  function val(v){
    if(v===undefined)return "Value.undef";
    if(v===null)return "Value.null";
    if(typeof v==="string")return "(.str "+wireText(v)+")";
    if(typeof v==="boolean")return "(.bool "+v+")";
    if(typeof v==="number"){assert.ok(Number.isSafeInteger(v));return "(.num ("+v+"))";}
    const expr=Array.isArray(v)?"Value.arr ["+v.map(val).join(",")+"]":
      "Value.obj ["+Object.entries(v).map(([k,x])=>"("+wireText(k)+","+val(x)+")").join(",")+"]";
    if(!values.has(expr)){const id="daValue"+values.size;values.set(expr,id);defs.push("private def "+id+" := "+expr);}
    return values.get(expr);
  }
  const start=(index,blockType)=>({type:"block-start",index,blockType});
  const delta=(index,text,reasoning=false)=>({type:reasoning?"reasoning-delta":"text-delta",index,text});
  const call=(index,id,name,argumentsDelta)=>({type:"tool-call-delta",index,id,...name===undefined?{}:{name},argumentsDelta});
  const close=(index,block)=>({type:"block-end",index,block});
  const finish=(kind,replayState)=>({type:"finish",reason:{kind},...replayState===undefined?{}:{replayState}});
  const text=t=>({type:"text",text:t}),tool=(id,name,args)=>({type:"tool-call",id,name,arguments:args});
  let prefixes=0,sets=0,unknown=0;
  function read(xs){
    const a=new BlockAssembler(), acc=new AssistantStreamAccumulator();
    let state="({} : State)";
    const visiblePrefixes=[];
    function snapshot(){
      const id="da"+prefixes++;
      defs.push("private def "+id+" : State := "+state);
      let body,raw;
      try{body=a.blocks();raw=a.replayState;}catch(e){assert.match(e.message,/cannot assemble incomplete block/);unknown++;}
      const fmt=xs=>"["+xs.map(x=>wireText(JSON.stringify(x))).join(",")+"]";
      const expr="((allBlocks "+id+").map (fun bs => (DshReplayWriter.selected (kind "+id+") bs).map jsText))";
      observe.observe("("+expr+" == "+(body===undefined?"none":"some "+fmt(body))+")",true);
      const visible=a.interruptedBlocks();visiblePrefixes.push(visible);
      observe.observe("((interrupted "+id+").map jsText == "+fmt(visible)+")",true);
      observe.observe("jsText "+id+".reason == "+wireText(JSON.stringify(a.finish)),true);
      observe.observe("jsText "+id+".usage == "+wireText(JSON.stringify(a.usage??null)),true);
      if(body!==undefined){
        observe.observe("(((allBlocks "+id+").map (fun bs => jsText (replayAfter "+id+" bs))) == some "+wireText(JSON.stringify(raw??null))+")",true);
        const ids=body.filter(b=>b.type==="tool-call").map(b=>b.id);
        observe.observe("((allBlocks "+id+").any (fun bs => duplicate (DshReplayWriter.selected (kind "+id+") bs)))",new Set(ids).size!==ids.length);
      }
      state=id;
    }
    snapshot();
    for(const [time,c] of xs.entries()){
      const delivered=acc.push({time,chunk:c}).chunk;
      a.push(delivered);state="push "+state+" ("+chunkTerm(delivered,val)+")";snapshot();
    }
    sets++;return visiblePrefixes;
  }
  read([delta(8,"one"),delta(2,"two",true),start(8,"tool-call"),delta(8," later",true),close(2,text("closed")),
    delta(2,"ignored"),close(2,tool("again","again","x")),start(0,"tool-call"),finish("max-tokens",{response:{v:1},blocks:["a","b","c"]}),
    {type:"usage",usage:{inputTokens:2}},finish("stop",{response:{v:2},blocks:["q"]}),finish("stop")]);
  read([start(9,"tool-call"),call(9,"first","old","{"),call(9,"second","","}"),call(9,"last",undefined," "),call(9,"","new","!"),
    close(1,tool("","other","{}")),finish("stop",{response:{},blocks:[1,2],extra:9}),finish("max-tokens",{response:{},blocks:[1,2],extra:9}),
    finish("max-tokens",{response:{},extra:9}),finish("stop",{response:{},blocks:[]})]);
  read([start(1,"extension"),delta(2,"visible"),close(1,{type:"image",mimeType:"image/png",data:"AA=="}),close(3,{type:"extension",body:"retained"}),
    start(4,"tool-call"),close(4,{type:"reasoning",text:"authoritative"})]);
  read([delta(0,"\ufeff\u3000"),delta(0,"\uf6ff"),delta(9,"\ud83d"),delta(9,"\ude03"),delta(10,"\u2029\u00a0",true),delta(10,"x"),
    close(0,{type:"reasoning",text:"\ufeff"}),delta(0,"invisible")]);
  read([start(-1,"tool-call"),start(1.5,"tool-call"),start(1e21,"tool-call"),close(0,text("a")),close(0,text("b"))]);
  const twins=["first","second"].map(secret=>read([call(5,secret,secret,secret),delta(2,"shown"),
    close(5,tool(secret,secret,secret)),delta(9,"ok",true)]));
  assert.deepEqual(...twins);
  console.log(sets+" streams, "+prefixes+" observed prefixes, "+unknown+" prefixes with incomplete unsupported blocks, "+observe.write()+" comparisons");
}
