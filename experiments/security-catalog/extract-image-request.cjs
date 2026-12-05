// Lower the pinned decisions and string templates. Collection operations are
// translated in ImageRequest.lean and checked against their callers here.
const assert=require("node:assert/strict");
module.exports=function({dsh,ts,decl,only}){
  const content=dsh("llm/llm/src/content.ts"), images=dsh("llm/llm-deepseek/src/images.ts");
  const ser=decl(dsh("llm/llm-deepseek/src/serialize.ts"),"serialize");
  const replace=decl(content,"replaceOffloadedImages");
  function ordered(n,parts){
    let s=n.getText().replace(/\s/gu,"");
    for(const p of parts){const i=s.indexOf(p);assert.ok(i>=0,p);s=s.slice(i+p.length);}
  }
  ordered(replace,["for(const[index,block]ofblocks.entries())","next??=blocks.slice(0,index)",
    "next.push({type:'text',text:placeholder(block.attachment)})","continue","next?.push(block)"]);
  ordered(only(content,n=>ts.isFunctionDeclaration(n)&&n.name?.text==="projectOffloadedImages"&&n.body),
    ["messages.map((message)=>","replaceOffloadedImages(message.content,placeholder)","content===message.content?message:{...message,content}"]);
  ordered(decl(images,"prepareImages"),["projectOffloadedImages(history,ref=>offloadedImageText(ref,access(ref)))",
    "if(!messages.some(message=>contentHasImage(message.content)))return{messages,versions}","model?.inputModalities?.includes('image')!==true||attachments===undefined",
    "message.role!=='user'&&message.role!=='tool'&&contentHasImage(message.content)","for(constmessageofmessages)",
    "for(constrefofimageRefs(message.content))","if(!versions.has(ref.attachmentId))","versions.set(ref.attachmentId,awaitattachments.readImageRequest(",
    "assertImagesFit(messages,versions,connection,'raw')"]);
  ordered(decl(images,"imageRefs"),["for(constblockofblocks)","if(block.type==='image')yieldblock.attachment"]);
  ordered(decl(images,"prepareFileIds"),["files.resolveAll(versions)","for(const[index,message]ofmessages.entries())","letimage=0",
    "for(constrefofimageRefs(message.content))","files.record(version,ids.get(ref.attachmentId)","message:index+1,image:++image"]);
  ordered(decl(content,"offloadedImagePrefixCount"),["lengths.reduce((sum,bytes)=>sum+bytes,0)",
    "lengths.length-budget.maxImages","total-budget.maxBytes","if(excessCount===0&&excessBytes===0)return0",
    "Math.ceil(excessCount/countQuantum)*countQuantum","Math.ceil(excessBytes/byteQuantum)*byteQuantum",
    "for(constimageBytesoflengths)","removeBytes===0||(byteQuantum===1?removedBytes>=removeBytes:removedBytes>removeBytes)",
    "if(count>=removeCount&&byteTargetMet)break","removedBytes+=imageBytes","count+=1"]);
  ordered(decl(content,"requiredImageOffload"),["for(constmessageofmessages)","visitImageBlocks(message.content,(block)=>",
    "if(block.offloaded===true)return","constbytes=versionBytes(block)","budget.representation==='base64'?base64Length(bytes):bytes"]);
  ordered(ser,["if(block.type==='text')returnblock.text?","if(block.type==='reasoning'||block.type==='tool-call')return[]",
    "if(block.type!=='image')returnunsupported","images.get(block.attachment.attachmentId)","fileIds?.get(block.attachment.attachmentId)",
    "if(fileIds!==undefined&&fileId===undefined)","requestImageHandleText(block.attachment,version,access(block.attachment))",
    "type:'base64',media_type:version.mediaType,data:Buffer.from(version.data).toString('base64')","type:'file',file_id:fileId",
    "type:'tool_result',tool_use_id:message.toolCallId,content:input(message.content)","input([block])","previous.content.push(...content)",
    "message.content=[...results,...message.content.filter(block=>block.type!=='tool_result')]"]);
  ordered(decl(dsh("llm/llm-deepseek/src/request-extensions.ts"),"prepareRequestExtensions"),["awaitprepare({body,...options})",
    "Object.keys(extensions.fields)","if(Object.hasOwn(body,field))","JSON.stringify({...body,...extensions.fields})",
    "constbase=JSON.stringify(body)","return{payload:base,accept:","return{payload,"]);
  const adapter=dsh("llm/llm-deepseek/src/adapter.ts");
  ordered(only(adapter,n=>ts.isPropertyDeclaration(n)&&n.name?.text==="imageAccess"),["this.dependencies.resolveAttachments?.()","attachments===undefined?undefined:this.dependencies.resolveImageAccess?.(attachments,ref)"]);
  const request=decl(adapter,"request");
  ordered(request,["awaitprepareImages(","awaitthis.dependencies.resolveAuth(","awaitprepareFileIds(","serialize(options,connection,history,versions,this.imageAccess","awaitprepareRequestExtensions(","constresponse=awaitfetch(","body:extensions.payload,redirect:'error'"]);
  const dest=decl(content,"offloadedImageText"), handle=decl(content,"requestImageHandleText"), norm=decl(content,"normalizedAccessText");
  function expression(n,bindings){
    const raw=n.getText();
    if(Object.hasOwn(bindings,raw))return bindings[raw];
    if(ts.isStringLiteral(n)||ts.isNoSubstitutionTemplateLiteral(n))return JSON.stringify(n.text);
    if(ts.isTemplateExpression(n)){
      const out=[JSON.stringify(n.head.text)];
      for(const span of n.templateSpans)out.push(expression(span.expression,bindings),JSON.stringify(span.literal.text));
      return "("+out.join(" + ")+")";
    }
    if(ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.PlusToken)
      return "("+expression(n.left,bindings)+" + "+expression(n.right,bindings)+")";
    throw Error("Unexpected image text expression: "+raw);
  }
  const ret=n=>only(n,ts.isReturnStatement).expression;
  const ext=decl(content,"extension").body.statements[0].caseBlock.clauses.filter(ts.isCaseClause);
  const extExpr=ext.reduceRight((rest,c)=>"mt === "+JSON.stringify(c.expression.text)+" ? "+JSON.stringify(c.statements[0].expression.text)+" : "+rest,'""');
  const textFn=(name,args,node,bindings)=>"function irq"+name+"("+args.split(" ").map(s=>s+": string").join(", ")+"): string { return "+expression(node,bindings)+"; }";
  const omit=only(replace,n=>ts.isIfStatement(n)&&n.expression.getText().includes("offloaded")).expression.getText()
    .replace("block.type","tag").replace("block.offloaded === true","marked");
  const identity=ret(decl(content,"imageIdentity")), noPath=only(dest,n=>ts.isIfStatement(n)).thenStatement.statements[0].expression;
  const handleBranch=ret(handle);
  return [
    "function irqOmit(tag: string, marked: boolean): boolean { return "+omit+"; }",
    "function irqExtension(mt: string): string { return "+extExpr+"; }",
    textFn("Named","name id",identity.whenFalse,{"quoted(ref.name)":"name","ref.attachmentId":"id"}),
    textFn("Access","p w h mt ext",ret(norm),{"quoted(access.readonlyPath)":"p","ref.width":"w","ref.height":"h","ref.mediaType":"mt","extension(ref.mediaType)":"ext"}),
    textFn("Identity","label",dest.body.statements[0].declarationList.declarations[0].initializer,{"imageIdentity(ref)":"label"}),
    textFn("NoPath","id",noPath,{"identity":"id"}),
    textFn("WithPath","id access",dest.body.statements.at(-1).expression,{"identity":"id","normalizedAccessText(ref, access)":"access"}),
    textFn("Preview","label w h",handle.body.statements[0].declarationList.declarations[0].initializer,{"imageIdentity(ref)":"label","version.width":"w","version.height":"h"}),
    textFn("PreviewNoPath","preview",handleBranch.whenTrue,{preview:"preview"}),
    textFn("PreviewPath","preview access",handleBranch.whenFalse,{preview:"preview","normalizedAccessText(ref, access)":"access"})
  ].join("\n")+"\n";
};
