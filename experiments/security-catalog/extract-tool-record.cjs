// Project branch expressions from the fixed session and history validators.
const assert=require("node:assert/strict");
module.exports=function({dsh,ts,decl,only}){
  const session=dsh("core/session/src/index.ts"),surface=dsh("core/session/src/surface.ts");
  const compact=n=>n.getText().replace(/\s/gu,"");
  const fields=decl(session,"MESSAGE_ROLE_BY_TYPE").initializer.properties;
  const roles=fields.map(p=>[p.name.text,p.initializer.text]);
  const types=decl(surface,"SURFACE_EVENT_TYPES").initializer.arguments[0].elements.map(e=>e.text);
  assert.deepEqual(roles.map(p=>p[0]).sort(),types.slice().sort());
  const fn=(name,params,expr)=>"function "+name+"("+params+"): boolean { return "+expr+"; }";
  const history=decl(surface,"assertDeveloperHeader");
  function rejects(node,reason,bindings){
    const test=only(node,n=>ts.isIfStatement(n)&&(ts.isThrowStatement(n.thenStatement)||
      n.thenStatement.statements?.length===1&&ts.isThrowStatement(n.thenStatement.statements[0]))&&n.thenStatement.getText().includes(reason)).expression;
    let raw=test.getText();for(const [from,to] of bindings){assert.ok(raw.includes(from),from);raw=raw.replaceAll(from,to);}
    return raw;
  }
  const validation=decl(surface,"validateSessionEventData");
  const checked=compact(validation);
  for(const piece of ["(event.type==='developer/message')!==(message['role']==='developer')",
    "message['content'].some((block:unknown)=>isRecord(block)&&(block['type']==='tool-addition'||block['type']==='tool-removal'))",
    "if(typeofblock['toolName']!=='string'||block['toolName'].length===0)",
    "if(block['type']==='tool-addition'){hasAdditions=true", "if(hasAdditions?!isEventSeq(data['headerSeq']):Object.hasOwn(data,'headerSeq'))"])
    assert.ok(checked.includes(piece),piece);
  const cls=only(session,n=>ts.isClassDeclaration(n)&&n.name?.text==="Session");
  const ctor=compact(cls.members.find(ts.isConstructorDeclaration));
  let rest=ctor;
  for(const step of ["newSurfaceManager(this.log,SessionLogOffset(0),projections)","for(const[index,source]ofseed.entries())",
    "assertSessionEventEnvelope(snapshot,index)","if(snapshot.seq!==index)","this.surfaceManager.validateNext(snapshot)","this.log.push("]){
    const position=rest.indexOf(step);assert.ok(position>=0,step);rest=rest.slice(position+step.length);
  }
  const plan=compact(decl(surface,"planSurfaceEvent"));
  assert.ok(plan.includes("constindex=seq-baseSeqreturnindex<events.length?events[index]:candidates?.[index-events.length]"));
  assert.ok(plan.indexOf("assertDeveloperHeader(event,read)")>plan.indexOf("constread="));
  assert.ok(compact(decl(surface,"validateNext")).includes("planSurfaceEvent(this._state,event,expectedSeq,this.log,this.baseSeq,this.projections)"));
  const h=compact(history);
  for(const part of ["if(event.type!=='developer/message')return","validateSessionEventData(event,",
    "if(event.data.headerSeq===undefined)return","constheaderEvent=read(headerSeq)",
    "if(block.type!=='tool-addition')continue","headerEvent.data.header.tools?.filter(tool=>tool.name===block.toolName)??[]"])
    assert.ok(h.includes(part),part);
  const messageCheck=decl(session,"assertMessageEventShape");
  const msg=compact(messageCheck);
  for(const part of ["type==='user/message'?record:record?.['message']","messageRecord['role']!==expectedRole",
    "typeof(messageasRecord<string,unknown>)['id']!=='string'","['id']===''",
    "typeof(sourceasRecord<string,unknown>)['kind']!=='string'","['kind']===''",
    "!Array.isArray(messageRecord['content'])","sourceRecord['kind']!=='system-prompt'",
    "sourceRecord['kind']!=='model'||!hasProviderModel(sourceRecord)","sourceRecord['kind']!=='tool'",
    "typeofsourceRecord['callId']!=='string'","sourceRecord['callId']===''","messageRecord['toolCallId']!==sourceRecord['callId']"])
    assert.ok(msg.includes(part),part);
  const replay=compact(decl(dsh("core/session/src/tool-history.ts"),"apply"));
  for(const part of ["this.headers.set(event.seq,tools)","this.headers.get(headerSeq)",
    "consttool=definitions?.find(tool=>tool.name===block.toolName)","return[tool]"])
    assert.ok(replay.includes(part),part);
  assert.ok(compact(decl(session,"toolHistory")).includes("this.toolHistoryProjection.apply(event)"));
  const pair=compact(decl(session,"hasProviderModel"));
  assert.ok(pair.includes("typeofpair['provider']==='string'&&pair['provider'].length>0&&typeofpair['model']==='string'&&pair['model'].length>0"));
  const checkShape=compact(decl(session,"assertCurrentLlmShape"));
  assert.ok(checkShape.includes("if(!isMessageEventType(type))returnassertMessageEventShape(event,"));
  assert.ok(compact(decl(session,"assertSessionEventEnvelope")).includes("validateSessionEventData(eventasSessionEvent,"));
  const pred=decl(surface,"isEventSeq").body.statements[0].expression.getText()
    .replace("typeof value === 'number'","number").replace("Number.isSafeInteger(value)","safe")
    .replace("value >= 0","nonnegative").replace("Object.is(value, -0)","negativeZero");
  const role=roles.reduceRight((next,[k,v])=>"tag === "+JSON.stringify(k)+" ? "+JSON.stringify(v)+" : "+next,'""');
  return ["function trRole(tag: string): string { return "+role+"; }",
    fn("trIndex","number: boolean, safe: boolean, nonnegative: boolean, negativeZero: boolean",pred),
    fn("trWrongRole","actual: string, expected: string",rejects(messageCheck,"message must have role",
      [["messageRecord['role']","actual"],["expectedRole","expected"]])),
    fn("trWrongSystem","kind: string",rejects(messageCheck,"must have system-prompt source",[["sourceRecord['kind']","kind"]])),
    fn("trWrongModel","kind: string, pair: boolean",rejects(messageCheck,"must have model source",
      [["sourceRecord['kind']","kind"],["hasProviderModel(sourceRecord)","pair"]])),
    fn("trWrongTool","kind: string, text: boolean, id: string",rejects(messageCheck,"must have tool source",
      [["sourceRecord['kind']","kind"],["typeof sourceRecord['callId'] !== 'string'","!text"],["sourceRecord['callId']","id"]])),
    fn("trInline","owns: boolean",rejects(validation,"omit inline tool definitions",[["Object.hasOwn(block, 'tool')","owns"]])),
    fn("trBadRef","ref: number, pos: number, tag: string",rejects(history,"earlier request/header",
      [["headerSeq","ref"],["event.seq","pos"],["headerEvent?.type","tag"]])),
    fn("trBadCount","count: number",rejects(history,"exactly one tool",[["definitions.length","count"]])),
    fn("trIncomplete","text: boolean, record: boolean",rejects(history,"complete tool definition",
      [["typeof definition.description !== 'string'","!text"],["isRecord(definition.parameters)","record"]])),
    fn("trBadDefer","present: boolean, enabled: boolean",rejects(history,"deferLoading must",
      [["Object.hasOwn(definition, 'deferLoading')","present"],["definition.deferLoading !== true","!enabled"]]))].join("\n")+"\n";
};
