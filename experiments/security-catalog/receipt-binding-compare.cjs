// Run the pinned registry and real prompt controller. Receipt IDs deliberately
// repeat across independent, in-memory Session objects.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs");
const uploads=file("client/file-upload/src/index.ts"),commands=file("api/session-controller/src/commands.ts");
const list=xs=>"["+xs.join(",")+"]";
class RemoteError extends Error {constructor(code,message,details){super(message);Object.assign(this,{code,details});}}
const guard=uploads.statements.find(n=>n.name?.text==="PromptFileBindingGuard");
const env={RemoteError,remoteErrorOf:e=>e instanceof RemoteError?e:undefined,AttachmentError:class extends Error {}};
const resolveFiles=load(declarations(commands,["resolvePromptFileReceipts"]),"resolvePromptFileReceipts",env);
const Controller=methods(commands,["prompt"],{...env,createUserMessage:x=>x,resolvePromptFileReceipts:resolveFiles});
const defs=["open ReceiptBinding",
  'private def blank : World := fun _ => {}',
  'private def observe (s : State) (id : String) := match resolve s id with | none => #[] | some a => #[toString a.saved,(a.imageBytes.map toString).getD "file",((s.index id).bind s.request).getD "unbound"]',
  'private def render (p : Resolved) : String := match p with | .plain _ v => v | .stored a => toString a.saved',
  'private def rows (s : State) (parts : List Part) := (expand s parts).map (fun (xs,ids) => (xs.map render).toArray ++ #["ids"] ++ ids.toArray)'
];
const check=oracle(out,"ReceiptBindingObservations","ReceiptBinding",defs);
function registry(){
  let nextId;
  const cls=uploads.statements.find(n=>n.name?.text==="FileUploads");
  const names=["stagedFiles","agentResolution","stage","resolve","bindPrompt","retire","observeSessionEvent","retirePrompt"];
  const body=cls.members.filter(n=>names.includes(n.name?.text)||n.getText().startsWith("constructor(")).map(n=>n.getText()).join("\n");
  const Upload=load("class FileUploads extends Base {"+body+"}","FileUploads",{...env,Base:class{constructor(ctx){this.ctx=ctx;}},
    randomUUID:()=>nextId,PromptFileBindingGuard:load(guard.getText(),"PromptFileBindingGuard"),
    fileNotStaged:load(declarations(uploads,["fileNotStaged"]),"fileNotStaged",env)});
  const listeners=new Map();
  const u=new Upload({effect(){},on:(tag,f)=>listeners.set(tag,f),agents:new Map()});
  const agents=[0,1].map(()=>({id:"A",session:{}}));
  const stage=(i,id,n,bytes)=>{
    nextId=id;u.ctx.agents.set("A",agents[i]);
    u.stage(agents[i],{type:bytes==null?"file":"image",attachment:n,...bytes==null?{}:{encodedBytes:bytes}});
  };
  const obs=(i,id)=>{
    const entry=u.stagedFiles.get(agents[i].session)?.get(id),resolved=u.resolve(agents[i],id);
    if(!resolved)return [];
    return [String(resolved.attachment),String(resolved.encodedBytes??"file"),entry.requestId??"unbound"];
  };
  return {u,agents,stage,obs,listeners};
}
const input=[{type:"text",text:"hello"},{type:"file",receiptId:"x"},{type:"file",receiptId:"y"},{type:"file",receiptId:"x"}];
const leanParts='[.plain "text" "hello",.file "x",.file "y",.file "x"]';
const render=p=>p.type==="text"?p.text:String(p.attachment);
function histories(){
  const {u,agents,stage,obs,listeners}=registry(),state=[],handles=[[],[]];
  function inspect(i,term){
    state.push("("+i+","+term+")");const name="world"+state.length;
    defs.push("private def "+name+" := ("+list(state)+" : List (Nat × Action)).foldl update blank");
    for(let k=0;k<2;k++){
      for(const id of ["x","y"])check.observe("observe ("+name+" "+k+") "+L(id),obs(k,id));
      let actual=[];
      try {const a=resolveFiles(input,id=>u.resolve(agents[k],id));actual=[[...a.content.map(render),"ids",...a.receiptIds]];}
      catch(e){assert.equal(e.details.reason,"FILE_NOT_STAGED");}
      check.observe("(rows ("+name+" "+k+") "+leanParts+").toList.toArray",actual);
    }
  }
  function add(i,id,n,bytes){stage(i,id,n,bytes);inspect(i,".stage "+L(id)+" ⟨"+n+","+(bytes==null?"none":"some "+bytes)+"⟩");}
  function bind(i,ids,rid){
    try{handles[i].push(u.bindPrompt(agents[i],ids,rid));}catch(e){assert.equal(e.details.reason,"FILE_NOT_STAGED");}
    inspect(i,".bind "+list(ids.map(L))+" "+L(rid));
  }
  function settle(i,t,commit){if(commit)handles[i][t].commit();else handles[i][t][Symbol.dispose]();inspect(i,".settle "+t+" "+commit);}
  function event(i,tag,kind,rid){
    listeners.get("session/event")(agents[i].session,{type:tag,data:{source:{kind,...rid!==undefined?{rpcId:rid}:{}}}});
    inspect(i,".event "+L(tag)+" "+L(kind)+" "+(rid!==undefined)+" "+L(typeof rid)+" "+L(typeof rid==="string"?rid:""));
  }
  add(0,"x",11);add(1,"x",99);bind(0,["x","y"],"R");add(0,"y",22,2);bind(0,["x","y","x"],"R");
  bind(1,["x"],"R");bind(0,["x"],"S");settle(0,1,false);settle(0,0,true);settle(0,0,false);
  event(0,"session/title","user","R");event(0,"user/message","tool","R");event(0,"user/message","user",1);
  event(0,"user/message","user",undefined);event(0,"user/message","user","R");settle(1,0,false);
  add(0,"x",33);bind(0,["x"],"T");add(0,"x",44);bind(0,["x"],"U");settle(0,2,false);
  u.retirePrompt(agents[0],"U");inspect(0,'.remove "U"');settle(0,3,false);
  listeners.get("session/disposed")(agents[1].session);inspect(1,".disposeSession");
}
async function controller({mode="queue",failure="",again=0,image=false,change="",retireInSend=false}={}) {
  const {u,agents,stage,obs}=registry(),agent=agents[0];
  stage(0,"x",11);stage(0,"y",22,image?2:undefined);
  const c=new Controller(),sent=[];
  let reads=0;
  c.hasPromptRequest=()=>++reads===again;
  c.resolveAgent=async()=>agent;c.agents={serializeImageAdmission:(_,fn)=>fn()};
  agent.model={current:()=>({provider:"fixture",model:"toy"})};
  c.ctx={fileUploads:u,agents:{get:()=>failure==="replaced"?agents[1]:agent},
    llm:{resolveModelInfo:async()=>({inputModalities:failure==="image"?["text"]:["text","image"]})},
    attachments:{admitPromptContent:async parts=>{
      if(change==="replace")stage(0,"x",42);
      if(change==="retire"){u.bindPrompt(agent,["x"],"earlier").commit();u.retirePrompt(agent,"earlier");}
      if(failure==="admission")throw Error("fixture content failed");
      return parts;
    }}};
  function send(kind,msg){
    assert.equal(kind,mode);
    assert.equal(obs(0,"x")[2],"R");
    sent.push(msg.content.map(render));
    if(retireInSend)u.retirePrompt(agent,"R");
    if(failure==="send")throw Error("fixture delivery failed");
  }
  agent.steer=m=>send("steer",m);agent.followup=m=>send("queue",m);
  const result=await c.prompt({sessionId:"A",requestId:"R",mode,content:input},{kind:"user",rpcId:"R"})
    .then(value=>value.accepted,()=>false);
  const n=defs.length,name="admission"+n;
  const img=image?"some 2":"none";
  defs.push("private def pre"+n+' := stage (stage {} "x" ⟨11,none⟩) "y" ⟨22,'+img+"⟩");
  // External changes during content admission happen only after the early guards.
  const changed=again!==1&&again!==2&&!(image&&failure==="image");
  const now=changed&&change==="replace"?"(stage pre"+n+' "x" ⟨42,none⟩)':changed&&change==="retire"?"({pre"+n+' with index := put pre'+n+'.index "x" none})':"pre"+n;
  const catchRead=failure==="image"||failure==="admission"?3:4;
  defs.push("private def "+name+" : Result String := admit pre"+n+" "+now+" "+leanParts+' "R" ⟨'+
    [again===1,again===2,failure!=="image",failure==="admission"?"fun _ => none":"fun xs => some (xs.map render)",again===3,
      true,failure!=="replaced",again===catchRead,"fun _ s => ("+(retireInSend?'retire s "R"':"s")+","+(failure!=="send")+")"].join(",")+"⟩");
  check.observe(name+".accepted",result);
  check.observe("("+name+".attempted.map List.toArray).toList.toArray",sent);
  for(const id of ["x","y"])check.observe("observe "+name+".ledger "+L(id),obs(0,id));
}
(async()=>{
  histories();
  for(const mode of ["steer","queue"])for(const image of [false,true]){
    for(const opts of [{},{again:1},{again:2},{again:3},{failure:"replaced"},{failure:"send"},{failure:"send",again:4},{failure:"send",retireInSend:true},
      {failure:"admission"},{change:"replace"},{change:"retire"}])await controller({mode,image,...opts});
    if(image)await controller({mode,image,failure:"image"});
  }
  console.log("Recorded "+check.write()+" receipt lifecycle and prompt delivery observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
