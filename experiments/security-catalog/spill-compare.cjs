// Exercise the two registered retention hooks and the local storage implementation.
// Normal saves use a private temp directory; scripted I/O failures use an in-memory handle.
const fs=require("node:fs"),fsp=require("node:fs/promises"),path=require("node:path"),crypto=require("node:crypto");
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const get=(source,names,env={})=>load(declarations(source,names),"({"+names.join(",")+"})",env);
const store=file("spill/spill-local/src/store.ts"), backend=file("spill/spill-local/src/index.ts"),
  policy=file("spill/spill-policy/src/index.ts"), retention=file("spill/spill-policy/src/retention.ts");
const meter=get(file("llm/token-meter/src/estimate.ts"),["estimateContent","estimateStructuralBlock","CHARS_PER_TOKEN","BLOCK_OVERHEAD"]);
const omission=get(file("util/output-retention/src/index.ts"),["describeOmitted"]);
const notice=get(file("spill/spill-policy/src/notice.ts"),["formatSpillNotice","OPEN","CLOSE","LOCATION","GUIDANCE_SEPARATOR"],omission);
const limits=get(retention,["retainContent","fitText","textSlice"]);
const {apply}=get(policy,["apply","retainable","GAP"],{...meter,...notice,...limits});
const names=get(store,["DEFAULT_ROOT_PREFIX","sessionDir","encodeSegment","isErrno"],{createHash:crypto.createHash,join:path.join});
const sandbox=fs.mkdtempSync(path.join(out,"spill-native-"));
const privateRoot=load("let defaultRoot;"+declarations(store,["privateRoot"]),"privateRoot",{
  tmpdir:()=>sandbox,mkdtempSync:fs.mkdtempSync,join:path.join,DEFAULT_ROOT_PREFIX:names.DEFAULT_ROOT_PREFIX});
const root=privateRoot();
assert.equal(privateRoot(),root);
if(process.platform!=="win32")assert.equal(fs.statSync(root).mode&0o077,0);

const q=JSON.stringify;
const list=(xs,fn)=>"["+xs.map(fn).join(",")+"]";
const tuple=xs=>"⟨"+xs.join(",")+"⟩";
const opt=(v,f)=>v===undefined?"none":"(some "+f(v)+")";
const bool=x=>String(!!x);
const leanString=s=>{
  if(s.length<100)return q(s);
  // Keep long uniform payloads compact while preserving the complete observed data.
  const runs=Array.from(s.matchAll(/(.)\1{15,}/gsu));if(!runs.length)return q(s);
  const parts=[];let end=0;
  for(const m of runs){
    if(m.index>end)parts.push(q(s.slice(end,m.index)));
    parts.push("(String.ofList (List.replicate "+[...m[0]].length+" (Char.ofNat "+m[1].codePointAt(0)+")))");
    end=m.index+m[0].length;
  }
  if(end<s.length)parts.push(q(s.slice(end)));
  return "("+parts.join(" ++ ")+")";
};
const ls=xs=>list(xs,leanString),b=s=>({type:"text",text:s});
const req=r=>tuple([r.owner.sessionId,r.source.toolName,r.source.callId,r.source.label,r.suggestedName,r.content].map(leanString));
const saved=r=>tuple([q(r.locator),r.bytes,q(r.retrievalHint)]);
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
const lines=["import SpillPreview","open HarnessSecurity HarnessSecurity.SpillStorage HarnessSecurity.SpillPreview",
  "private def root := "+q(root)];
let index=0,actualFiles=0;
function failure(code){return Object.assign(Error(code),{code});}
async function scenario(c,lookup){
  const id=index++, nonce=c.nonce??id.toString(16).padStart(12,"0");
  const {body=["α😀".repeat(24),"","ab".repeat(91)],replacement,cap=64,owner="session-a",available=true,
    tool="web_search",callId="call-"+id,kind="accept",nested=false,hasValue=false,log=false,
    script=["opened"],writeError,closeError,real=false,collision=false}=c;
  const events=[],requests=[],refs=[],warnings=[],handlers={};
  let existingDiagnostic;
  const operations={mkdir:async(dir,opts)=>{
    events.push("(.mkdir "+q(dir)+" "+opts.mode+")");assert.equal(opts.recursive,true);
    if(script[attempt]==="mkdir-error")throw failure("mkdir failure");
    if(real)await fsp.mkdir(dir,opts);
  },open:async(p,flags,mode)=>{
    events.push("(.openFile "+q(p)+" "+q(flags)+" "+mode+")");
    const ev=script[attempt++];assert.ok(ev,"unexpected extra open");
    if(!collision&&ev!=="opened")throw failure(ev);
    const handle=real?await fsp.open(p,flags,mode):undefined;
    return {writeFile:async s=>{
      events.push("(.write "+q(p)+" "+leanString(s)+")");
      if(writeError)throw failure(writeError);
      if(handle)await handle.writeFile(s);
    },close:async()=>{
      events.push("(.close "+q(p)+")");
      if(handle)await handle.close();
      if(closeError)throw failure(closeError);
    }};
  }};
  let attempt=0,randomCalls=0;
  const {saveTextFile}=get(store,["saveTextFile"],{...names,...operations,join:path.join,
    randomBytes:n=>{randomCalls++;assert.equal(n,6);return Buffer.from(nonce,"hex");}});
  const Local=methods(backend,["saveText"],{saveTextFile,brandString:x=>x});
  const local=Object.assign(new Local(),{root});
  const storeService={saveText:async input=>{
    requests.push(input);
    if(collision) {
      const existing=path.join(names.sessionDir(root,input.owner.sessionId),nonce+"-"+names.encodeSegment(input.suggestedName));
      await fsp.mkdir(path.dirname(existing),{recursive:true,mode:0o700});await fsp.writeFile(existing,"original",{flag:"wx",mode:0o600});
      try {await local.saveText(input);assert.fail("exclusive open must fail");}
      catch(e){assert.equal(e.code,"EEXIST");assert.equal(await fsp.readFile(existing,"utf8"),"original");existingDiagnostic=String(e);throw e;}
    }
    const r=await local.saveText(input);refs.push(r);
    if(real){
      actualFiles++;
      assert.equal(await fsp.readFile(r.locator,"utf8"),input.content);
      assert.equal((await fsp.stat(r.locator)).size,r.bytes);
      if(process.platform!=="win32")for(const p of [r.locator,path.dirname(r.locator)])assert.equal((await fsp.stat(p)).mode&0o077,0);
    }
    return r;
  }};
  const ctx={on:(k,fn)=>{handlers[k]=fn;},get:k=>k==="spillStore"&&available?storeService:undefined,logger:{warn:s=>warnings.push(s)}};
  apply(ctx,{maxInlineTokens:cap});
  const exec={name:tool,callId,...(owner===null?{}:{agent:{session:{header:{id:owner}}}}),...(nested?{parent:{}}:{})};
  const blocks=body.map(b),decision={kind,...(hasValue?{value:null}:{}),...(replacement?{content:replacement.map(b)}:{})};
  let retained,finalResult;
  if(log){
    const result=await handlers["tools/ptc-dispatch-log"]({exec,name:tool,subCallId:callId},async()=>blocks);
    if(result!==blocks)retained=result.map(x=>x.text);
  }else{
    let result;
    if(lookup){
      finalResult=await lookup.complete(async(actualExec,prior,next)=>{
        const original=await next();
        const effective=await handlers["tools/post-execute"](actualExec,prior,async()=>original);
        result=effective===original?decision:effective;
        return effective;
      });
    }else result=await handlers["tools/post-execute"](exec,{content:blocks,isError:false},async()=>decision);
    if(result!==decision)retained=result.content.map(x=>x.text);
  }
  assert.ok(requests.length<=1&&refs.length<=1&&warnings.length<=1);assert.equal(randomCalls,requests.length);
  const origin=log?".log":"(.post "+q(kind)+" "+hasValue+" "+nested+")";
  const input=tuple([origin,q(tool),q(callId),opt(owner===null?undefined:owner,q),bool(available),cap,ls(body),opt(replacement,ls)]);
  const steps=list(script,v=>v==="opened"?".opened":v==="mkdir-error"?'(.mkdirError "Error: mkdir failure")':"(.openError "+q(v)+" "+q(collision?existingDiagnostic:"Error: "+v)+")");
  const field=tuple([opt(refs[0],saved),opt(retained,ls),opt(warnings[0],q)]);
  const expected=tuple([opt(requests[0],req),"["+events.join(",")+"]","(some "+field+")"]);
  const digestFn="(fun key => if key = "+q(owner??"")+" then "+q(sha(owner??""))+" else "+q("0".repeat(64))+")";
  if(lookup){
    const view="⟨[],[],[],none,("+lookup.term+".finished.map (fun f => envelope f.result))⟩";
    lines.push("#guard published "+q(owner)+" "+q(callId)+" root "+digestFn+" "+q(nonce)+
      " [.opened] none none "+view+" == some ("+expected+",some "+jsonExpr(finalResult)+")");
  }else{
    lines.push("#guard observe "+input+" root "+digestFn+" "+q(nonce)+" "+steps+" "+
      opt(writeError,x=>q("Error: "+x))+" "+opt(closeError,x=>q("Error: "+x))+" == "+expected);
  }
}
async function main(){
  const many="k".repeat(49984);
  for(const c of [
    {body:[],cap:0},{body:[many],cap:12500},{body:[many+"😀"],cap:12500,real:true},
    {body:[many],replacement:["short"],cap:12500},{body:["short"],replacement:[many+"x"],cap:12500,real:true,owner:"session-b"},
    {cap:0,real:true},{cap:100,body:["😀".repeat(400)],real:true,owner:"session-b",tool:"résumé"},
    {cap:100,body:["p".repeat(220),"😀".repeat(170),"q".repeat(177)],real:true},
    {cap:100,body:["", "z".repeat(650), "","OK"],real:true},
    {kind:"block",cap:1},{hasValue:true,cap:1},{nested:true,cap:1},{tool:"read",cap:1},
    {nested:true,log:true,cap:1,real:true,callId:"sub-call"},{log:true,cap:10,replacement:["ignored"]},
    {owner:null,cap:1},{available:false,cap:1},{owner:null,available:false,cap:1},
    {cap:1,script:["ENOENT","ENOENT","opened"]},{cap:1,script:["ENOENT","EACCES"]},
    {cap:1,script:["mkdir-error"]},{cap:1,script:["EEXIST"],real:true,collision:true},
    {cap:1,nonce:"ffeeffeeffee",owner:"ordinary-one",real:true},{cap:1,nonce:"ffeeffeeffee",owner:"ordinary-two",real:true},
    {cap:1,writeError:"write failure"},{cap:1,closeError:"close failure"},{cap:1,writeError:"write failure",closeError:"close failure"}
  ])await scenario(c);
  for(const raw of ["","report.txt",".","..","résumé 2026","~","😀","漢字",String.fromCharCode(0xd800)]) {
    const units=Array.from({length:raw.length},(_,i)=>raw.charCodeAt(i));
    lines.push("#guard segment ["+units.join(",")+"] == "+q(names.encodeSegment(raw)));
  }
  // Compare the independent scalar-aligned splitter to the original binary
  // search, including budgets where one whole empty block consumes framing.
  const samples=[[],[""],["a"],["😀"],["a😀b𐐷xyz"],["","😀","","tail",""],
    ["a".repeat(15),"😀".repeat(11),"一".repeat(9)],["😀x".repeat(13),"","z".repeat(20)]];
  for(const texts of samples)for(const budget of [0,1,2,3,4,5,6,7,8,9,10,13,16,17,23,32,51,73]){
    const got=limits.retainContent(texts.map(b),budget,x=>meter.estimateContent([x]));
    assert.equal(got.omittedImages,0);
    lines.push("#guard (let e := splitContent "+budget+" "+ls(texts)+"; (e.head,e.tail,bytes e.middle)) == ("+
      ls(got.head.map(x=>x.text))+","+ls(got.tail.map(x=>x.text))+","+got.omittedBytes+")");
  }
  fs.writeFileSync(path.join(out,"SpillObservations.lean"),lines.join("\n")+"\n");
  console.log(index+" stock spill policy/storage traces; "+actualFiles+" reference files verified");
}
// Preserve the full native return value and metadata without expanding the
// repetitive public page text to hundreds of KB in every generated assertion.
function jsonExpr(value){
  if(value===null)return "Lean.Json.null";
  if(typeof value==="string")return "(Lean.toJson "+leanString(value)+")";
  if(typeof value==="boolean")return "(Lean.toJson "+value+")";
  if(Array.isArray(value))return "(Lean.Json.arr #["+value.map(jsonExpr).join(",")+"])";
  if(typeof value!=="object")throw Error("unexpected search result value");
  return "(Lean.Json.mkObj ["+Object.entries(value).map(([k,v])=>"("+q(k)+","+jsonExpr(v)+")").join(",")+"])";
}
module.exports={
  async search(slot,exec,prior,term,definitions,phrase){
    if(!index){
      lines[1]+=" HarnessSecurity.WebEgress HarnessSecurity.Authorization HarnessSecurity.SearchResult Lean";
      lines.push(...definitions.filter(x=>x.startsWith("private def ")));
    }
    const owner="search-session",callId="search-call-"+index;
    exec.callId=callId;exec.agent.session.header={id:owner};
    slot.tools={};slot.contentProjectors=new WeakMap();slot.contentFinalizers=new WeakMap();
    const compact=phrase?term.replaceAll(q(phrase),leanString(phrase)):term;
    await scenario({real:true,body:prior.content.map(x=>x.text),owner,callId,cap:12500},{term:compact,
      complete:async handler=>{
        slot.ctx={logger:{warn:msg=>{throw Error(msg);}},events:{dispatch:()=>[]},
          waterfall:async(_,event,arg,r,next)=>{assert.equal(event,"tools/post-execute");return handler(arg,r,next);}};
        return slot.complete(exec,{kind:"post-result",result:prior});
      }});
  },
  finish(){
    assert.equal(actualFiles,2);
    fs.writeFileSync(path.join(out,"SpillSearchObservations.lean"),lines.join("\n")+"\n");
  }
};
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
