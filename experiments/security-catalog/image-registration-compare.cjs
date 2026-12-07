const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {register} = require("./image-read-compare.cjs");
const {memoryStore,hash,uuid} = require("./image-store-compare.cjs");
const {runSlot} = require("./pty-launch-compare.cjs");

module.exports = async function compare({out,keys,services,layers,toolSchema}) {
  const key = "read_image", actor = keys.get(11), terms = [], observed = [];
  Object.assign(actor,{session:{requestHeader:()=>undefined},options:{provider:"local",model:"image"}});
  const lines = ["import ImageRegistryLink","open HarnessSecurity ImageRegistration",
    'private def registry (xs : List WebFsSurface.Change) : Registry := ⟨false,false,xs,some,[(13,[])],11,[]⟩',
    'private def fsSite : WebFsSurface.Change := .fs true (· == "read_image") (fun _ => ⟨13,⟨71,false⟩,{}⟩)',
    'private def foreignSite : WebFsSurface.Change := .external (.install ⟨11,"read_image",⟨72,false⟩,{}⟩)',
    'private def observe (r : Registry) (s : Selection) := (selected r s "read_image").map fun (i,site) =>',
    '  (i.definition,i.registration,site == Site.fs)'];
  const ids = new WeakMap(), siteOf = new WeakMap();
  let stock, removeStock;
  function backend(mode) {
    const result=memoryStore(mode);
    Object.assign(result.service.imageLimits,{maxMessageImageBytes:8,mediaTypes:["image/png"]});
    return result;
  }
  let activeStore=backend("new");
  lines.push('private def imageHost : ImageReadAuthority.Host :=',
    '  ⟨true,fun _ => ⟨none,none,some "local",some "image"⟩,fun _ _ _ => some ["image"],',
    '   fun _ _ => some (some "/workspace"),"/base",fun _ => true,fun _ => ".png",fun _ => true,',
    '   fun _ p _ => some ⟨"image-key",p⟩,fun _ _ => true,fun _ _ => some 2,fun _ _ _ => some [[21,22]],id,8,8⟩',
    'private def store : ImageStoreAuthority.Store := ⟨"/dsh",'+JSON.stringify(uuid)+',String.intercalate "/",',
    '  fun _ => '+JSON.stringify(hash)+',8,fun _ => some "image/png",fun _ _ => some [91,92,93]⟩',
    'private def effects (r : Registry) (s : Selection) (gate : String) (replies : List ImageStoreIR.Reply) :=',
    '  let reqs := ImageRegistryLink.entries r s 13 71 79 0 [⟨"1","read_image"⟩] gate',
    '    ⟨true,true,"ask",false,false,false,"allowed-once"⟩ ⟨true,false,false,false,false,false,true,false,true⟩',
    '    (fun _ => ("image.png",1)) imageHost',
    '  reqs.flatMap fun | .stream .. => [] | .save p => (ImageStoreAuthority.prepared store p).toList.flatMap fun bs =>',
    '    ImageStoreAuthority.lower store bs (ImageStoreIR.execute (fun hist _ => replies[hist.length]?.getD .ok) [] (ImageStoreProgram.program true)).2');
  const ctx = {get:k=>k==="attachments"?activeStore.service:{resolveModelInfo:async()=>({inputModalities:["image"]})},
    workingDirectory:{ensure:async a=>{assert.equal(a,actor);return "/workspace";}},
    fs:{resolve:async p=>({targetKey:"image-key",displayPath:p}),stat:async()=>({type:"file",size:2}),
      readBytes:async()=>Buffer.from([21,22])},emit(){},
    tools:{register(def){stock=toolSchema.defineTool(def);return installStock();}}};
  function installStock(){
    const token=terms.length;
    removeStock=services[4].register(stock);
    const reg=layers.peek(keys.get(13)).tools.get(key);
    ids.set(reg,token);siteOf.set(reg,true);terms.push("fsSite");
  }
  register(ctx);
  const foreign={...stock,execute:async()=>{observed.push("foreign");return {};}};
  const signal=new AbortController().signal;
  function acquire() {return services[1].resolve({agent:actor,signal});}
  const old=await acquire();
  const step=(token,defined=71,closed=false)=>"(.step 11 "+closed+' false [⟨"read_image",⟨'+defined+',some '+token+'⟩,false,some true,false⟩])';
  async function sample(set,lean,gate="allow",expectLink=undefined){
    const {operands,trace}=activeStore;
    trace.length=0;
    const visible=services[1].executable(key,actor,set);
    const reg=visible&&services[1].view(actor).registrations.get(key);
    const expected=reg?"some ("+(visible===stock?71:72)+",some "+ids.get(reg)+","+siteOf.get(reg)+")":"none";
    lines.push("#guard observe (registry ["+terms.join(",")+"]) "+lean+" == "+expected);
    observed.length=0;operands.length=0;
    await runSlot({name:key},actor,signal,gate,"allowed-once",false,{file_path:"image.png"},
      (name,owner,current)=>services[1].executable(name,owner,current),set);
    assert.deepEqual(observed,gate==="allow" && visible===foreign?["foreign"]:[]);
    const linked=operands.filter(op=>op.startsWith("(.link "));
    assert.equal(linked.length,Number(expectLink ?? (gate==="allow" && visible===stock)));
    const replies=trace.map(row=>row.slice(row.indexOf(",")+1,-1));
    lines.push("#guard effects (registry ["+terms.join(",")+"]) "+lean+" "+JSON.stringify(gate)+" ["+replies.join(",")+"] == ["+operands.join(",")+"]");
  }
  await sample(undefined,".live");await sample(old,step(0));await sample(old,step(0),"deny");
  const undoForeign=services[1].register(foreign);
  const local=layers.peek(actor).tools.get(key);
  ids.set(local,1);siteOf.set(local,false);terms.push("foreignSite");
  await sample(old,step(0));await sample(undefined,".live");
  const shadow=await acquire();await sample(shadow,step(1,72));
  undoForeign();terms.push("(.external (.undo 1))");
  await sample(old,step(0));await sample(shadow,step(1,72));
  removeStock();terms.push("(.external (.undo 0))");await sample(undefined,".live");
  installStock();await sample(old,step(0));await sample(undefined,".live");
  const next=await acquire();await sample(next,step(4));
  for (const mode of ["home","write","existing","checksum","protect","syncObjects"]) {
    activeStore=backend(mode);
    await sample(next,step(4),"allow",mode!=="home" && mode!=="write");
  }
  next.dispose();await sample(next,step(4,71,true));
  shadow.dispose();old.dispose();removeStock();
  fs.writeFileSync(path.join(out,"ImageRegistrationObservations.lean"),lines.join("\n")+"\n");
  console.log("19 scoped DSH definition lookups and batch dispatch comparisons");
};
