// Observe the real BM25 candidate list and full rank order. The Lean model
// abstracts scoring; check its candidate, limit, receipt and activation
// projections against the stock tool rather than predicting numeric scores.
module.exports=async function compare({compiler,pi,out,manager,loop,env,fixture}) {
  const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,pi);
  const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
  const tree=file("coding-agent/src/extensions/tool-search/tool.ts");
  const code=tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
  const Type={Object:x=>x,Optional:x=>x,Number:()=>({type:"number"}),String:()=>({type:"string"})};
  const {createToolSearchToolDefinition,Bm25Ranker}=load(code,"({createToolSearchToolDefinition,Bm25Ranker})",{Type});
  const stock=file("coding-agent/src/extensions/tool-search/index.ts");
  const createExtension=load(declarations(stock,["createToolSearchExtension"]),"createToolSearchExtension",{createToolSearchToolDefinition});
  const q=JSON.stringify, list=xs=>"["+xs.map(q).join(",")+"]";
  const lines=["import PiToolSearchAuthority","open HarnessSecurity PiInvocation PiRestoreTools PiPendingTools PiToolSearchAuthority Lean",
    "private def view (x : Live) := names x.state",
    'private def cat (infos : List (String × String × Nat)) : Catalog := ⟨⟨fun _ => false,false,fun _ => false,false,fun _ => false,',
    ' fun k => ((infos.find? (fun i => i.1==k)).map (fun i => i.2.1)).getD "direct"⟩,[],',
    ' infos.map (fun i => ⟨i.1,i.2.2,i.2.2⟩),fun _ => false⟩',
    "private def j (s : String) := (Json.parse s).toOption.getD .null",
    "private def rows := ["+manager.fileEntries.map(r=>"(j "+q(q(r))+")").join(",")+"]",
    'private def initial (c : Catalog) : Live := ⟨c,(fromOpened c.policy [] ["+tool_search"] ⟨rows,true,false⟩ rows.length).getD ⟨[],[],[]⟩⟩'];
  let ranking,documents;
  const rank=Bm25Ranker.prototype.rank;
  Bm25Ranker.prototype.rank=function(query,docs,limit) {
    documents=docs.map(d=>d.name);
    ranking=rank.call(this,query,docs,docs.length).map(d=>d.name);
    return rank.call(this,query,docs,limit);
  };
  let queries=0,attempts=0;
  for(const [query,limit] of [["archive",1],["archive",4],["archive_read",2],["notfound",3]]) {
    const calls=[],extension=[], senv=env([],extension),s=senv.s;
    const api={registerTool:d=>extension.push(d),getActiveTools:()=>s.getActiveToolNames(),
      getAllTools:()=>s.getAllTools(),setActiveTools:n=>s.setActiveToolsByName(n)};
    // The stock extension factory registers the real tool; only its backing
    // extension API and the harmless target tool bodies are provided here.
    createExtension()(api);
    const specs=[["archive_read","deferred"],["archive_index","codemode"],["archive_direct","direct"],["archive_hidden","hidden"]];
    for(const [i,[name,level]] of specs.entries())extension.push(Object.assign(fixture(name,i+2,{exposure:level},calls),{defaultActive:false}));
    s._refreshToolRegistry({activeToolNames:["tool_search"]});
    s.sessionManager=manager;
    s._restoreToolsFromTranscript(["+tool_search"]);
    assert.ok(s._pendingToolNames.has("later"));
    const defs=[["tool_search","model-only",1],...specs.map(([n,e],i)=>[n,e,i+2])];
    const catalog="c"+queries;
    lines.push("private def "+catalog+" := cat ["+defs.map(([n,e,i])=>"("+q(n)+","+q(e)+","+i+")").join(",")+"]");
    for(let round=0;round<2;round++) {
      const search=s.agent.state.tools.find(t=>t.name==="tool_search");
      assert.ok(search);
      const result=await search.execute("search",{query,limit},new AbortController().signal);
      const claimed=result.details.loaded;
      assert.deepEqual(claimed,ranking.slice(0,limit));
      assert.ok(s._pendingToolNames.has("later"));
      const id="s"+queries+"_"+round, order="r"+queries+"_"+round, hits="h"+queries+"_"+round;
      lines.push("private def "+id+" := "+(round===0?"initial "+catalog:"loadMatches s"+queries+"_0 h"+queries+"_0"),
        "private def "+order+" : List String := "+list(ranking),
        "private def "+hits+" := rankedNames "+id+" "+order+".contains (fun a b => "+order+".idxOf a ≤ "+order+".idxOf b) "+limit,
        "#guard candidates "+id+" == "+list(documents),"#guard "+hits+" == "+list(claimed),
        "#guard (loadMatches "+id+" "+hits+").state.pending == "+list([...s._pendingToolNames]),
        "#guard view (loadMatches "+id+" "+hits+") == "+list(s.getActiveToolNames()));
      for(const [name] of specs) {
        const before=calls.length,tools=s.agent.state.tools;
        await loop.executeToolCalls({tools,messages:[]},{content:[{type:"toolCall",id:"target",name,arguments:{count:7}}]},
          {toolExecution:"parallel"},new AbortController().signal,async()=>{});
        const token=calls.length===before?undefined:calls[before].token;
        lines.push("#guard ((loadMatches "+id+" "+hits+").state.active.find? (fun t => t.name=="+q(name)+")).map Tool.definition == "+
          (token===undefined?"none":"some "+token));
        attempts++;
      }
    }
    queries++;
  }
  fs.writeFileSync(path.join(out,"PiToolSearchAuthorityObservations.lean"),lines.join("\n")+"\n");
  console.log("Pi stock tool_search:",2*queries,"queries,",attempts,"subsequent model call attempts");
};
