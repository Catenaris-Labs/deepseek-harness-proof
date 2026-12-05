// Translate the scalar guards and pin the order of the structural operations.
const assert = require("node:assert/strict");
module.exports = function ({dsh, ts, decl}) {
  const surface = dsh("core/session/src/surface.ts");
  function ordered(name, fragments) {
    let body = decl(surface, name).body.getText().replace(/\s/g, "");
    for (const fragment of fragments) {
      const offset = body.indexOf(fragment);
      assert.ok(offset >= 0, name + " missing " + fragment);
      body = body.slice(offset + fragment.length);
    }
  }
  ordered("planSurfaceEvent", ["validateSurfaceMetadata(event)", "assertDeveloperHeader(event,read)",
    "if(projection!==undefined)", "if(MESSAGE_PROJECTION_EVENT_TYPES.has(event.type))", "if(surfaceOp===undefined)return",
    "if(surfaceOp==='append')", "replacementRange(state,surfaceOp)", "assertSourceEventReferences(event,range.shadowedSeqs)",
    "assertToolResultRewrite(event,range.shadowedSeqs,read)", "assertSystemHeadRewrite(event,state,range.startIdx,range.shadowedSeqs,read)"]);
  ordered("replacementRange", ["state.nodes.indexOf(op.startSeq)", "startIdx===-1", "state.nodes.indexOf(op.endSeq)",
    "endIdx===-1", "startIdx>endIdx", "state.nodes.slice(startIdx,endIdx+1)"]);
  ordered("assertSourceEventReferences", ["sources.add(source)", "sources.size!==raw.length",
    "shadowedSeqs.filter(seq=>!sources.has(seq))","if(missing.length>0)"]);
  ordered("assertToolResultRewrite", ["originalRest={...original.data}", "replacementRest={...event.data}",
    "...original.data.message,content:null", "...event.data.message,content:null", "!isDeepEqualJson(originalRest,replacementRest)"]);
  ordered("applySurfacePlan", ["state.nodes.push(plan.seq)", "state.nodes.splice(plan.startIdx,plan.endIdx-plan.startIdx+1,plan.seq)",
    "state.projectedMessages.set(seq,message)"]);
  function guards(name, specs) {
    const fn = decl(surface, name);
    const tests = [];
    function visit(n) {
      if (ts.isIfStatement(n)) tests.push(n.expression.getText());
      ts.forEachChild(n, visit);
    }
    visit(fn.body);
    assert.equal(tests.length, specs.length, name);
    return specs.flatMap(([out, params, replacements], i) => {
      if (!out) return [];
      let expr = tests[i];
      for (const [from,to] of replacements) {
        assert.ok(expr.includes(from), name + ": " + from);
        expr = expr.replaceAll(from,to);
      }
      return ["function "+out+"("+params+"): boolean { return "+expr+"; }"];
    });
  }
  const catalog = dsh("core/session/src/known-event-types.ts");
  function strings(name, field) {
    const elements = decl(catalog, field).initializer.arguments[0].elements;
    assert.ok(elements.length && elements.every(ts.isStringLiteral));
    return "function "+name+"(): string[] { return "+JSON.stringify(elements.map(e => e.text))+"; }";
  }
  ordered("surfaceOpOf", ["!isSurfaceEligibleType(event.type)", "!KNOWN_SESSION_EVENT_TYPES.has(event.type)&&event.ignorable===true",
    "if(raw.surfaceOp!==undefined)", "if(raw.sourceEventSeqs!==undefined)", "if(op===undefined)", "if(op==='append')returnop", "!isReplaceOp(op)"]);
  ordered("validateSurfaceMetadata", ["surfaceOpOf(event)", "op.startSeq>=event.seq||op.endSeq>=event.seq",
    "if(op!==undefined)assertSourceEventReferences(event,[])"]);
  ordered("isReplaceOp", ["Object.keys(op).length===3", "Object.hasOwn(op,'op')", "Object.hasOwn(op,'startSeq')",
    "Object.hasOwn(op,'endSeq')", "op['op']==='replace'", "isEventSeq(op['startSeq'])", "isEventSeq(op['endSeq'])"]);
  ordered("assertSourceEventReferences", ["event.type==='assistant/message'&&raw!==undefined", "!Array.isArray(raw)",
    "raw.length===0", "!isEventSeq(source)", "source>=event.seq"]);
  return [strings("surfRewriteKnown", "KNOWN_SESSION_EVENT_TYPES"), strings("surfRewriteReserved", "MESSAGE_PROJECTION_EVENT_TYPES"),
    ...guards("assertSystemHeadRewrite", [
    ["surfRewritePastHead","start: number",[["startIdx","start"]]],
    ["surfRewriteUnprotected","tag: string",[["head?.type","tag"]]],
    ["surfRewriteBadHead","tag: string, count: number",[["event.type","tag"],["shadowedSeqs.length","count"]]]]),
    ...guards("assertToolResultRewrite", [
    ["surfRewriteNonTool","tag: string",[["event.type","tag"]]],
    ["surfRewriteBadCount","count: number",[["shadowedSeqs.length","count"]]],
    ["surfRewriteWrongTarget","tag: string",[["original?.type","tag"]]],
    ["surfRewriteChanged","equal: boolean",[["isDeepEqualJson(originalRest, replacementRest)","equal"]]]])].join("\n")+"\n";
};
