const assert = require("node:assert/strict");
module.exports = function uploadIndex({dsh,ts,decl,only}) {
  const tree=n=>dsh("llm/llm-deepseek/src/"+n+".ts");
  const index=tree("upload-index"), store=tree("file-store");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const has=(n,...parts)=>{for(const p of parts)assert.ok(compact(n).includes(p),p);};
  const arrow=(n,method)=>only(n,x=>ts.isCallExpression(x)&&x.expression.getText().endsWith("."+method)).arguments[0];
  const get=decl(index,"get"),commit=decl(index,"commit"),remove=decl(index,"remove");
  const match=arrow(get,"find").body.getText().replaceAll("candidate.scope","storedScope")
    .replaceAll("candidate.variantId","storedVariant").replaceAll("variantId","variant");
  const fresh=decl(index,"reusable").body.statements[0].expression.getText().replace("record.expiresAt","expiry");
  const retain=arrow(commit,"filter").body.getText().replace("reusable(record, now, refreshMarginMs)","fresh")
    .replaceAll("record.scope","storedScope").replaceAll("candidate.scope","scope")
    .replaceAll("record.variantId","storedVariant").replaceAll("candidate.variantId","variant");
  has(arrow(commit,"find"),"record.scope===candidate.scope","record.variantId===candidate.variantId","&&reusable(");
  has(commit,"withFileLock(this.path,async()=>","return{record:existing,accepted:false}","records.push(candidate)","awaitthis.save(","return{record:candidate,accepted:true}");
  has(remove,"withFileLock(this.path,","record.scope===scope&&invalidated.has(","records.length!==index.records.length");
  has(decl(index,"clear"),"withFileLock(this.path,","record.scope!==scope");
  const key=only(remove,n=>ts.isTemplateExpression(n)&&n.templateSpans[0].expression.getText()==="record.variantId");
  assert.deepEqual(key.templateSpans.map(x=>[x.expression.getText(),x.literal.text]),[["record.variantId","\0"],["record.fileId",""]]);
  has(decl(index,"deepSeekFileScope"),"createHash('sha256')",".update(baseURL.replace(", ".update('\\0').update(credentials).digest('hex')");
  has(decl(tree("auth-headers"),"serializeAuthHeaders"),"JSON.stringify(Object.entries(headers).sort(","left.localeCompare(right)");
  has(decl(store,"fileScope"),"deepSeekFileScope(messagesApiRoot(connection.baseURL),serializeAuthHeaders(connection.headers))");
  const ensure=decl(store,"ensureUploaded");
  const inFlightKey=only(ensure,n=>ts.isTemplateExpression(n)&&n.templateSpans[0].expression.getText()==="scope");
  assert.deepEqual(inFlightKey.templateSpans.map(x=>[x.expression.getText(),x.literal.text]),[["scope","\0"],["version.variantId",""]]);
  has(decl(index,"parseRecord"),"/^[0-9a-f]{64}$/u.test(record.scope)","/^sha256:[0-9a-f]{64}$/u.test(record.variantId)");
  has(ensure,"this.index.get(scope,version.variantId","if(cached)return{record:cached,uploaded:false}",
    "this.inflight.get(key)","waitForUpload(active,signal)","this.inflight.set(key,shared)","if(this.inflight.get(key)===shared)this.inflight.delete(key)");
  has(decl(store,"uploadOnce"),"scope,attachmentId:version.attachment.attachmentId,variantId:version.variantId,fileId:remote.id",
    "this.index.commit(candidate,","if(!committed.accepted)","client.delete(candidate.fileId","return{record:committed.record,uploaded:committed.accepted}");
  has(only(store,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="release"),"this.client(connection).delete(record.fileId","this.index.remove(scope,[{variantId:version.variantId,fileId:record.fileId}])");
  has(decl(tree("request-files"),"resolveAll"),"this.files.ensureUploaded(version,this.connection","ids.set(id,result.record.fileId)");
  const block=tree("serialize");has(block,"fileIds?.get(block.attachment.attachmentId)","source:{type:'file',file_id:fileId}");
  has(decl(index,"load"),"absent(error)||errorinstanceofInvalidUploadIndexError","return{formatVersion:3,records:[]}");
  const parse=decl(index,"parseIndex");has(parse,"index.formatVersion!==3","index.records.map(parseRecord)","keys.has(key)","keys.add(key)");
  const api=tree("files-api"), decode=decl(api,"parseFileObject"), upload=decl(api,"upload");
  has(decode,"Math.floor(Date.parse(wire.created_at)/1_000)","id:brandString<DeepSeekFileIdType>(wire.id)","bytes:wire.size_bytes");
  const invalid=only(decode,n=>ts.isIfStatement(n)&&n.expression.getText().includes("wire.mime_type")).expression;
  // Presence and safe-integer flags describe the host JSON, Number and Date observations.
  // Leave the original disjunction and its ordering intact for LemmaScript.
  const atoms=[
    ["typeof wire.id !== 'string'","!idString"],["wire.id.length === 0","emptyId"],
    ["wire.type !== 'file'","!fileType"],["typeof wire.mime_type !== 'string'","!mimeString"],
    ["typeof wire.size_bytes !== 'number'","!sizeNumber"],["!Number.isSafeInteger(wire.size_bytes)","!sizeSafe"],
    ["wire.size_bytes < 0","size < 0"],["!Number.isSafeInteger(createdAt)","!createdSafe"],
    ["createdAt < 0","created < 0"],["typeof wire.filename !== 'string'","!nameString"],
    ["wire.filename.length === 0","emptyName"]
  ];
  let rejected=invalid.getText();
  for(const [source,target] of atoms){assert.ok(rejected.includes(source),source);rejected=rejected.replace(source,target);}
  const expiry=only(upload,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="expiresAt").initializer.getText()
    .replace("file.createdAt","created").replace("input.expiresAfterSeconds","seconds");
  const once=decl(store,"uploadOnce");
  const mismatch=only(once,n=>ts.isIfStatement(n)&&n.expression.getText().includes("remote.bytes")).expression.getText()
    .replace("remote.bytes","size").replace("version.data.byteLength","submitted");
  const millis=only(once,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="expiresAt").initializer.getText()
    .replace("remote.expiresAt","expiry");
  has(upload,"parseFileObject(awaitresponseJson(response,'upload'),'upload')");
  has(decl(api,"request"),"if(response.ok)returnresponse");
  const save=decl(index,"save");
  const writer=only(save,n=>ts.isCallExpression(n)&&n.expression.getText()==="writeFileAtomic");
  assert.equal(writer.arguments[0].getText(),"this.path");
  has(writer,"JSON.stringify(index,undefined,2)");
  const mode=key=>Number(writer.arguments[2].properties.find(p=>p.name.getText()===key).initializer.getText());
  const changed=decl(index,"remove").body;
  const guardText=only(changed,n=>ts.isIfStatement(n)&&n.expression.getText().includes("records.length")).expression.getText();
  assert.equal(guardText,only(decl(index,"clear"),n=>ts.isIfStatement(n)&&n.expression.getText().includes("records.length")).expression.getText());
  return [
    "function uploadFileMode(): number { return "+mode("mode")+"; }",
    "function uploadDirectoryMode(): number { return "+mode("dirMode")+"; }",
    "function uploadRowsChanged(remaining: number, original: number): boolean { return "+guardText.replace("index.records.length","original").replace("records.length","remaining")+"; }",    "function uploadMetaRejected(idString: boolean,emptyId: boolean,fileType: boolean,mimeString: boolean,sizeNumber: boolean,sizeSafe: boolean,size: number,createdSafe: boolean,created: number,nameString: boolean,emptyName: boolean): boolean { return "+rejected+"; }",
    "function uploadSizeMismatch(size: number,submitted: number): boolean { return "+mismatch+"; }",
    "function uploadExpiry(created: number,seconds: number): number { return "+expiry+"; }",
    "function uploadMillis(expiry: number): number { return "+millis+"; }",
    "function uploadIndexMatch(storedScope: string,storedVariant: string,scope: string,variant: string): boolean { return "+match+"; }",
    "function uploadIndexFresh(expiry: number,now: number,refreshMarginMs: number): boolean { return "+fresh+"; }",
    "function uploadIndexRetain(fresh: boolean,storedScope: string,storedVariant: string,scope: string,variant: string): boolean { return "+retain+"; }",
    "function uploadIndexGeneration(variant: string,file: string): string { return variant + "+JSON.stringify(key.templateSpans[0].literal.text)+" + file; }"
  ].join("\n")+"\n";
};