// Extract decisions from the active adapter and check the order of observable
// collection, async reads and conversion at the pinned TypeScript call sites.
const assert=require("node:assert/strict");
module.exports=function({dsh,ts,decl,only}){
  const dir="llm/llm-pi-ai/src/", ctx=dsh(dir+"context.ts"), adapter=dsh(dir+"adapter.ts");
  const stream=decl(adapter,"streamWithSnapshot");
  function ordered(n,parts){
    let src=n.getText().replace(/\s/gu,"");
    for(const p of parts){const i=src.indexOf(p);assert.ok(i>=0,p);src=src.slice(i+p.length);}
  }
  ordered(stream,["options.messages.some(message=>contentHasImage(message.content))","containsImage&&!model.input.includes('image')",
    "containsImage?this.config.resolveAttachments?.():undefined","containsImage&&attachments===undefined","attachments===undefined?toPiContext(",
    ":awaittoPiContext(","bindThinkingToPrefix(converted,","snapshot.models.streamSimple(model,context,"]);
  ordered(decl(ctx,"assertSupportedHistory"),["message.role!=='developer'&&message.content.some(","block.type==='tool-addition'||block.type==='tool-removal'",
    "message.role!=='user'&&message.role!=='tool'&&contentHasImage(message.content)","message.role==='system'&&message.content.some(block=>block.type!=='text')"]);
  ordered(decl(ctx,"collectImageRefs"),["for(constblockofblocks)","if(block.type==='image')","if(block.offloaded!==true)refs.set(block.attachment.attachmentId,block.attachment)"]);
  ordered(decl(ctx,"prepareRequestImages"),["for(constmessageofmessages)collectImageRefs(message.content,refs)","constorderedRefs=[...refs.values()]",
    "awaitPromise.all(orderedRefs.map(","attachments.readImageRequest(ref,requestImageTarget(ref,budget),signal)","orderedRefs.entries()","versions.set(ref.attachmentId,prepared[index]"]);
  ordered(decl(ctx,"splitSystemPrompt"),["for(constmessageofoptions.messages)","if(message.role!=='system')break","text.push(extractTextContent(message.content))","options.messages.slice(end)"]);
  ordered(decl(ctx,"toPiContextWithImages"),["assertSupportedHistory(options.messages)","splitSystemPrompt(options)","awaitprepareRequestImages(split.messages",
    "requiredImageOffload(split.messages,","representation:'base64'","if(offloadImages>0)","projectOffloadedImages(split.messages,",
    "for(constmessageofexactMessages)","if(appendSharedHistory(","if(message.role==='tool')","toolResultOf(message,toolNames,userContent(","constcontent=userContent("]);
  ordered(decl(ctx,"userContent"),["for(constblockofblocks)","case'text':","block.text.length>0","case'image':","requestImages.get(block.attachment.attachmentId)",
    "requestImageHandleText(block.attachment,version,resolveImageAccess(block.attachment))","Buffer.from(version.data).toString('base64')","mimeType:version.mediaType",
    "if(content.every(block=>block.type==='text'))returnextractTextContent(content)","returncontent"]);
  ordered(decl(ctx,"toolResultOf"),["role:'toolResult'","toolNames.get(message.toolCallId)??'unknown'","typeofcontent==='string'","content||'(nooutput)'","message.isError??false"]);
  ordered(decl(ctx,"appendAssistant"),["toPiAssistant(message,","for(constblockofassistant.content)","if(block.type==='toolCall')toolNames.set("]);
  ordered(decl(dsh(dir+"prefix-binding.ts"),"bindThinkingToPrefix"),["message.role==='assistant'","withoutSignedThinking(message)","messages[index]=message"]);
  const replay=dsh(dir+"replay.ts");
  for(const name of ["foreignAssistant","replayedAssistant"]){
    ordered(decl(replay,name),["id:block.id,","name:block.name,"]);
  }
  const guards=decl(ctx,"assertSupportedHistory").body.statements[0].statement.statements;
  function fn(name,args,n,subs){
    let e=n.getText();
    for(const [a,b] of subs){assert.ok(e.includes(a),a);e=e.replace(a,b);}
    return "function pic"+name+"("+args+"): boolean { return "+e+"; }";
  }
  function test(p){return only(stream,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith(p)).expression;}
  const ch=guards[0].expression.right,non=guards[2].expression.right;
  return [
    fn("ModelDenied","containsImage: boolean, vision: boolean",test("containsImage && !model"),[["model.input.includes('image')","vision"]]),
    fn("StoreMissing","containsImage: boolean, store: boolean",test("containsImage && attachments"),[["attachments === undefined","!store"]]),
    fn("MisplacedChange","role: string, changes: boolean",guards[0].expression,[["message.role","role"],[ch.getText(),"changes"]]),
    fn("BadImageRole","role: string, image: boolean",guards[1].expression,[["message.role","role"],["message.role","role"],["contentHasImage(message.content)","image"]]),
    fn("BadSystem","role: string, other: boolean",guards[2].expression,[["message.role","role"],[non.getText(),"other"]]),
  ].join("\n")+"\n";
};
