const assert=require("node:assert/strict");
const fs=require("node:fs"),path=require("node:path");
module.exports=function(compiler,dsh,out,graph,descriptor){
  const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file}=require("./source-fixture.cjs")(compiler,dsh);
  const gateway=file("api/gateway/src/index.ts"),host=file("client/connection/src/rpc-host.ts");
  const client=file("api/gateway/src/client/index.ts"),connection=file("client/connection/src/client/rpc.ts");
  const encode=decl(gateway,"encodeRpcResult"),invoke=decl(gateway,"invokeRpc"),rpc=decl(host,"fullResponse");
  const code=n=>n.getText().replace(/\s+/g,"");
  const call=(n,k)=>only(n,x=>ts.isCallExpression(x)&&x.expression.getText()===k);
  assert.deepEqual(call(invoke,"encodeRpcResult").arguments.map(code),["value","prepared.descriptor.result"]);
  assert.equal(code(decl(invoke,"value").initializer),"awaitthis.invokePrepared(prepared)");
  assert.equal(code(decl(encode,"encoded").initializer),
    "codec.mode==='strict'?codec.encode?.(value,writeBytes)??value:encodeRuntimeResult(value,writeBytes)");
  const full=decl(gateway,"encodeRuntimeResult");
  assert.equal(code(call(full,"writeBytes")),"writeBytes(value,path)");
  assert.equal(code(call(full,"Object.keys").arguments[0]),"value");
  assert.equal(code(decl(full,"item").initializer),"Reflect.get(value,key)");
  const fields=decl(full,"fields"),keys=call(full,"Object.keys").parent;
  const statementsForFields=keys.statement.statements.map(code);
  assert.equal(code(fields.initializer),"{}");
  assert.deepEqual(statementsForFields.slice(0,3),["constitem:unknown=Reflect.get(value,key)",
    "if(key==='toJSON'&&typeofitem==='function')continue","constextracted=child(item,key)"]);
  assert.equal(code(keys.statement.statements.at(-1).elseStatement),"fields[key]=extracted");
  const s=decl(full,"extract").initializer.body.statements;
  assert.ok(s.some(n=>code(n)==="if(valueinstanceofUint8Array)returnwriteBytes(value,path)"));
  const child=decl(full,"child").initializer.body.statements.map(code);
  assert.deepEqual(child,["if(typeofvalue!=='object'||value===null)returnvalue","path.push(key)",
    "constextracted=extract(value,String(key))","path.pop()","returnextracted"]);
  const returned=encode.body.statements.at(-1).expression;
  assert.equal(code(returned.properties[2]),"...(attachments.length===0?{}:{attachments})");
  const literals=[],literal=require("./object-literal.cjs");
  function obj(name,node,bindings,flag=false,omit){
    literals.push(literal(ts,name,node,new Map(bindings),{boolean:flag,omit}));
  }
  // For an empty list the spread contributes zero fields.
  obj("successLiteral",returned,[["encoded","value"]],true,returned.properties[2]);
  const statements=rpc.body.statements;
  assert.equal(code(statements[0].expression),"!result.ok");
  assert.equal(code(statements[1]),"const{attachments,...success}=result");
  const errorBody=decl(statements[0],"body").initializer,successBody=decl(statements[2],"body").initializer;
  obj("httpFailure",errorBody,[["rpcId","id"],["result","result"]]);
  obj("httpSuccess",successBody,[["rpcId","id"],["success","result"]]);
  const failure=only(decl(gateway,"rpcFailure"),n=>ts.isReturnStatement(n)&&
    n.expression.properties[1].initializer.properties[0].initializer.getText()==="remote.code").expression;
  // The nested reason has already been translated by AccountWire.
  const errRow=failure.properties[1].initializer;
  obj("failureLiteral",failure,[[errRow,"reason"]],true);
  const parser=decl(connection,"parseConnectionResponse");
  const conditions=parser.body.statements.filter(ts.isIfStatement).map(n=>code(n.expression));
  assert.deepEqual(conditions,["!isRecord(value)||value.type!=='server-response'||typeofvalue.rpcId!=='string'",
    "!isRecord(result)","result.ok===true","result.ok!==false||!isRecord(result.error)",
    "typeoferror.code!=='string'||typeoferror.message!=='string'||!isRecord(error.details)"]);
  assert.equal(code(decl(connection,"isRecord").body.statements[0].expression),
    "typeofvalue==='object'&&value!==null&&!Array.isArray(value)");
  const successRead=only(parser,n=>ts.isIfStatement(n)&&code(n.expression)==="result.ok===true");
  const successFields=successRead.thenStatement.statements[0].expression.properties[1].initializer;
  assert.deepEqual(successFields.properties.map(code),["ok:true","value:result.value"]);
  const returnedResult=parser.body.statements.at(-1).expression.properties[1].initializer;
  const receivedReason=returnedResult.properties[1].initializer;
  obj("clientReason",receivedReason,[["error.code","code"],["error.message","message"],["error.details","details"]]);
  const reconstruct=only(decl(client,"rebuiltFailure"),ts.isNewExpression);
  assert.deepEqual(reconstruct.arguments.map(code),["error.codeasnever","error.message","error.detailsasnever"]);
  const fn=decl(connection,"createWebConnectionRpc"),browser=decl(client,"invoke");
  const match=only(fn,n=>ts.isIfStatement(n)&&code(n.expression)==="full.rpcId!==rpcId");
  assert.ok(code(match.thenStatement).includes("thrownewError("));
  const media=decl(fn,"full").initializer;
  assert.equal(code(media.whenFalse),"parseConnectionResponse(awaitresponse.json())");
  assert.equal(code(decl(browser,"value").initializer),
    "descriptor.result.mode==='strict'&&descriptor.result.decode!==undefined?descriptor.result.decode(result.value):result.value");
  const hook=ts.isConditionalExpression(decl(encode,"encoded").initializer);
  assert.ok(hook && descriptor.result.mode==="strict" && graph.encoder===undefined && !descriptor.result.encode && !descriptor.result.decode);
  // Preserve the full finite type graph as a fold, including union arms,
  // optional fields and literal values. Shared nodes are emitted just once.
  const ids=new Map([...graph.nodes.keys()].map((key,i)=>[key,"n"+i]));
  const quote=JSON.stringify;
  const defs=["def foldStateResult {α : Type} (scalar : String → α) (lit : String → α) (binary : α)",
    "    (choice : List α → α) (record : List (String × Bool × α) → α) : α :="];
  // Typert inserts each acyclic node after its children.
  const available=new Set();
  function ref(k){assert.ok(available.has(k),"non-topological type edge "+k);return ids.get(k);}
  for(const [id,n] of graph.nodes){
    let v;
    switch(n.kind){
      case "literal":v="lit "+quote(JSON.stringify(n.value));break;
      case "keyword":v="scalar "+quote(n.name);break;
      case "union":v="choice ["+n.types.map(ref).join(",")+"]";break;
      case "reference":assert.equal(n.target.name,"Uint8Array");assert.equal(n.target.kind,"standard");v="binary";break;
      case "object":v="record ["+n.members.map(m=>{assert.equal(m.kind,"property");return "("+quote(m.name)+","+m.optional+","+ref(m.type)+")";}).join(",")+"]";break;
      default:throw Error("Unsupported account result node "+n.kind);
    }
    available.add(id);
    defs.push("  let "+ids.get(id)+" := "+v);
  }
  defs.push("  "+ref(graph.root));
  const hasBinary=[...graph.nodes.values()].some(n=>n.kind==="reference" && n.target.name==="Uint8Array");
  if(!hasBinary)defs[0]=defs[0].replace("(binary :","(_binary :");
  const lean=["namespace HarnessSecurity.AccountUnaryData",...defs,...literals,
    "def strictEncodeHook : Bool := "+Boolean(descriptor.result.encode),
    "def strictDecodeHook : Bool := "+Boolean(descriptor.result.decode),"end HarnessSecurity.AccountUnaryData"];
  fs.writeFileSync(path.join(out,"AccountUnaryData.lean"),lean.join("\n")+"\n");
  const p=decl(encode,"encoded").initializer;
  const valid=statements[3].expression;
  const mount=only(browser,n=>ts.isIfStatement(n)&&code(n.expression)==="!mountActive(token)");
  function lower(n,env){
    let s=n.getText();for(const [key,value] of Object.entries(env)){assert.ok(s.includes(key),key);s=s.replaceAll(key,value);}return s;
  }
  const emitter=file("typert/generator/src/emitter.ts");
  const encoderClass=only(emitter,n=>ts.isClassDeclaration(n)&&n.name?.text==="ResultEncoderEmitter");
  const reference=only(encoderClass,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="reference");
  const guard=reference.body.statements[0];
  assert.equal(code(guard.thenStatement),"returnundefined");
  const funcs=["function auOmitEncoder(bytes: boolean): boolean { return "+
      lower(guard.expression,{"containsBytes(this.renderer, id)":"bytes"})+"; }",
    "function auStrict(mode: string): boolean { return "+lower(p.condition,{"codec.mode":"mode"})+"; }",
    "function auJson(absent: boolean, count: number): boolean { return "+lower(valid,{"attachments === undefined":"absent","attachments.length":"count"})+"; }",
    "function auMismatch(actual: string, expected: string): boolean { return "+lower(match.expression,{"full.rpcId":"actual","rpcId":"expected"})+"; }",
    "function auWithdrawn(mounted: boolean): boolean { return "+lower(mount.expression,{"mountActive(token)":"mounted"})+"; }"];
  fs.writeFileSync(path.join(out,"AccountUnaryProgram.ts"),funcs.join("\n")+"\n");
};
