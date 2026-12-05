// Lower the stock projection's predicates; insist on the actual traversal and
// dispatch sites so that changes to the collection operations require review.
const assert = require("node:assert/strict");
module.exports = function ({dsh,ts,decl,only}) {
  const dir="compaction/compaction-image-offload/src/";
  const project=decl(dsh(dir+"projection.ts"),"imageOffloadProjection").initializer;
  const rewrite=decl(dsh(dir+"project-message.ts"),"offloadMessageImages");
  const session=dsh("core/session/src/surface.ts");
  const catalog=decl(dsh("session/session-format-catalog/src/message-projections.ts"),"currentSessionMessageProjections");
  assert.deepEqual(catalog.initializer.elements.map(x=>x.getText()),["imageOffloadProjection"]);
  function ordered(node,parts){
    let s=node.getText().replace(/\s/gu,"");
    for(const part of parts){
      const at=s.indexOf(part);assert.ok(at>=0,part);s=s.slice(at+part.length);
    }
  }
  ordered(decl(dsh(dir+"index.ts"),"apply"),["ctx.sessions.registerMessageProjection(imageOffloadProjection)"]);
  ordered(decl(dsh("core/session/src/index.ts"),"deriveMessages"),["constnodes=surface.nodes","constgeneration=surface.contentGeneration",
    "if(generation!==this.derivedGeneration)","this.derived=[]","for(constseqofnodes.slice(this.derivedNodes))",
    "this.deriveEventMessage(this.log[seq]!)","if(msg)this.derived.push(msg)","return[...this.derived]"]);
  ordered(project,["type:'image/offload'","Object.keys(data).length!==1","!Array.isArray(data['targets'])",
    "data['targets'].length===0","constmessages=newMap","newSet(context.nodes)","for(consttargetofdata['targets']",
    "Object.keys(target).length!==2","!isIndex(target['seq'])","!Array.isArray(target['imageIndexes'])",
    "target['imageIndexes'].length===0","messages.has(seq)","!nodes.has(seq)","context.events[seq-context.baseSeq]",
    "letprevious=-1","for(constindexoftarget['imageIndexes']","!isIndex(index)||index<=previous",
    "previous=index","context.messages.get(seq)??(source.type==='user/message'?source.data:source.data.message)",
    "messages.set(seq,offloadMessageImages(message,target['imageIndexes']","returnmessages"]);
  ordered(rewrite,["letimageIndex=0","letselected=0","for(const[index,block]ofblocks.entries())",
    "letprojected=block","if(block.type===","if(imageIndex===indexes[selected])","if(block.offloaded===true)",
    "projected={...block,offloaded:true}","selected+=1","imageIndex+=1","next??=blocks.slice(0,index)",
    "next?.push(projected)","returnnext??blocks","visit(message.content)","selected!==indexes.length","deepFreeze({...message,content})"]);
  only(rewrite,x=>ts.isCallExpression(x)&&x.expression.getText()==="visit");
  ordered(only(session,n=>ts.isFunctionDeclaration(n)&&n.name?.text==="deriveEventMessage"),["projectedMessages?.get(event.seq)","if(projected!==undefined)returnprojected",
    "case'user/message':","returnevent.data","case'system/message':","case'developer/message':","case'assistant/message':",
    "if(event.data.message.content.length===0)returnnull","returnevent.data.message","case'tool/result':","returnevent.data.message"]);
  function guard(node,find,name,args,substitutions){
    const test=only(node,n=>ts.isIfStatement(n)&&find(n.expression.getText())).expression;
    let expr=test.getText();
    for(const [src,to] of substitutions){assert.ok(expr.includes(src));expr=expr.replaceAll(src,to);}
    return "function imgOff"+name+"("+args+"): boolean { return "+expr+"; }";
  }
  return [
    guard(project,t=>t.includes("source?.type"),"WrongTarget","tag: string",[["source?.type","tag"]]),
    guard(rewrite,t=>t.startsWith("block.type"),"Image","tag: string",[["block.type","tag"]]),
    guard(rewrite,t=>t.startsWith("imageIndex ==="),"Selected","ordinal: number, wanted: number",[["imageIndex","ordinal"],["indexes[selected]","wanted"]]),
    guard(rewrite,t=>t.startsWith("selected !=="),"Incomplete","selected: number, requested: number",[["indexes.length","requested"]])
  ].join("\n")+"\n";
};
