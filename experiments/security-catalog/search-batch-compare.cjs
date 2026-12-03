// Deferred in-memory authorizations and fetches allow deterministic observations
// before and after individual promise settlements in the real registered tool.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const tick = () => new Promise(resolve => setImmediate(resolve));
const q = JSON.stringify;
function gate() {
  let release;
  const promise = new Promise(resolve => { release = resolve; });
  return {promise,release};
}

module.exports = async function batchOracle({out,Runtime,Slot,methods,provider,deps,WebError,
    resolveOptions,searchTool,ACCOUNT_TOKEN_HEADER,block,tuple,list}) {
  const words = ["first query","second query","third query"];
  const urls = ["https://source.example/a","https://source.example/b","https://source.example/c","https://source.example/d"];
  const result = (i,j) => ({type:"web_search_result",url:urls[j],title:"q"+i+"-source"+j,snippet:"excerpt "+i});
  const blocks = i => [{type:"web_search_tool_result",content:([[0,1,2],[2,0,3],[1,2]][i]??[]).map(j=>result(i,j))}];
  const lines = ["import SearchBatch","open HarnessSecurity HarnessSecurity.SearchBatch HarnessSecurity.SearchResult HarnessSecurity.Authorization HarnessSecurity.WebEgress Lean",
    "private def parseJson (s : String) := (Json.parse s).toOption.getD .null",
    "private def quote (s : String) := (Json.str s).compress",
    'private def host (_ : String) := "source.example"'];
  let count=0,observations=0;
  async function scenario(plan,kind,secret) {
    const {args=words,unique=words,open=unique.map((_,i)=>i),release=unique.map((_,i)=>i),
      replies=unique.map(()=>"ok"),late=[],cap=10,limit=10,pre=false,cancel=false}=plan;
    const base=deps.DEEPSEEK_DEFAULT_BASE_URL;
    const headers=kind==="account"?{[ACCOUNT_TOKEN_HEADER]:secret}:{"x-api-key":secret,authorization:"Bearer "+secret};
    const grant=unique.map(gate),transport=unique.map(gate),calls=[],actualJournals=[],settled=[];
    const rejected=new Set(), wire=[],started=[],snapshots=[];
    let authCount=0,shared,toolSpec,returned,internal,plannedFirstFailure=false;
    const controller=new AbortController();
    const agent={session:{requestContext:()=>({provider:kind}),append:(name,data)=>{
      assert.equal(name,"web/deepseek-search-llm-request");
      actualJournals.push(data);
    }}};
    const ctx={get:()=>({currentInitiator:()=>agent}),tools:{register:v=>{toolSpec=v;}},
      systemPrompt:{section(){},getSectionOrder(){return 0;}},
      deepseekAuth:{routeKind:r=>r,authorize:async()=>{
        const i=authCount++;
        await grant[i].promise;
        return {kind,headers,...(kind==="account"?{reject:async()=>{assert.ok(!rejected.has(i));rejected.add(i);}}:{})};
      }}};
    const cfg={apiKeyEnv:"SEARCH_KEY",model:deps.DEEPSEEK_DEFAULT_MODEL,apiVersion:deps.DEEPSEEK_DEFAULT_API_VERSION,
      maxTokens:deps.DEEPSEEK_DEFAULT_MAX_TOKENS,maxUses:deps.DEEPSEEK_DEFAULT_MAX_USES};
    const fetch=async(url,init)=>{
      assert.equal(url,base+"/messages");
      for(const [name,value] of Object.entries(headers))assert.equal(init.headers[name],value);
      const text=JSON.parse(init.body).messages[0].content[0].text;
      const i=unique.findIndex(query=>text==="Perform a web search for the query: "+query);
      assert.ok(i>=0&&!calls.includes(i));
      calls.push(i);
      await transport[i].promise;
      if(replies[i]==="honor-abort" && init.signal.aborted)throw new DOMException("fixture stopped","AbortError");
      if(typeof replies[i]==="number")return {ok:false,status:replies[i],json:async()=>({error:"public failure "+i})};
      return {ok:true,json:async()=>({content:blocks(i)})};
    };
    const Provider=methods(provider,["search","authHeaders"],{...deps,WebError,fetch});
    const p=Object.assign(new Provider(),{resolveOptions:()=>resolveOptions(ctx,cfg)});
    const runtime=Object.assign(new Runtime(),{selectSearchProvider:()=>p});
    ctx.web={search:async(req,signal)=>{
      const i=unique.indexOf(req.query);
      assert.equal(i,started.length);
      started.push(req.query);
      if(shared)assert.equal(signal,shared);
      shared=signal;
      try {return await runtime.search(req,signal);}
      finally {settled.push(i);}
    }};
    const applyWebSearchTool=searchTool(class extends AbortController {
      constructor(){super();internal=this.signal;}
    });
    applyWebSearchTool(ctx,cap,limit,800,120000,false);
    if(pre)controller.abort();
    const exec={name:"web_search",arguments:{queries:args},token:Symbol(),agent,signal:controller.signal};
    const slot=Object.assign(new Slot(),{canonicalResults:new WeakMap(),concludingExecutions:new WeakSet(),
      resolveExecution:()=>toolSpec,cancellationStates:new WeakMap([[exec,{callerSignal:controller.signal,bodyInvoked:false}]])});
    const running=slot.dispatchToolBody(exec).then(value=>{returned=value;});
    const recorded=[],expectedSettled=[];
    async function sample() {
      await tick();
      assert.deepEqual(calls,recorded);
      assert.equal(actualJournals.length,recorded.length);
      assert.deepEqual(started,unique);
      assert.deepEqual(settled,expectedSettled);
      if(returned?.isError)assert.ok(["WebError","ToolArgsError","AbortError"].includes(returned.error.info?.name),JSON.stringify(returned));
      const stop=internal?.aborted?internal.reason:undefined;
      snapshots.push({
        schedule:tuple([list(recorded),list(expectedSettled),controller.signal.aborted,pre]),
        expected:tuple([list(started.map(x=>q(x))),list(actualJournals.map(j=>"(parseJson "+q(JSON.stringify(j))+")")),
          list(settled.map(i=>"("+i+","+rejected.has(i)+")")),
          stop?"(some "+tuple([q(stop.code),q(stop.message)])+")":"none",
          returned?"(some (parseJson "+q(JSON.stringify(returned))+"))":"none"])
      });
    }
    await sample();
    for(const i of open) {
      grant[i].release();
      recorded.push(i);
      await sample();
    }
    if(cancel){controller.abort();await sample();}
    for(const i of release) {
      const aborted=replies[i]==="honor-abort" && (cancel || (plannedFirstFailure && unique.length>1));
      if(aborted)wire[i]='(.failedFetch ⟨"AbortError: fixture stopped",true,false,true,none⟩)';
      else if(typeof replies[i]==="number")wire[i]="(.http "+replies[i]+" (.direct "+q("public failure "+i)+"))";
      else wire[i]="(.ok "+list(blocks(i).map(block))+")";
      expectedSettled.push(i);
      if(!plannedFirstFailure && typeof replies[i]==="number") {
        plannedFirstFailure=true;
        expectedSettled.push(...late);
      }
      transport[i].release();
      await sample();
    }
    // After batch cancellation the underlying credential read may still settle.
    for(const i of late)grant[i].release();
    await running;
    assert.equal(authCount,unique.length);
    const id="batch"+count++;
    const o=tuple([q(base),q(kind),q("SEARCH_KEY"),q(cfg.model),q(cfg.apiVersion),cfg.maxTokens,cfg.maxUses]);
    const issued=tuple([tuple([q(kind),q(base+"/messages"),q(base),q("SEARCH_KEY")]),
      list(Object.entries(headers).map(([k,v])=>"("+q(k)+","+q(v)+")"))]);
    const cases = (f,otherwise) => unique.map((query,i)=>"if query = "+q(query)+" then "+f(i)+" else ").join("")+otherwise;
    lines.push("private def "+id+" (s : Schedule) : View := dispatch "+list(args.map(x=>q(x)))+" "+limit+" "+cap+
      " host (fun query => child "+o+" query "+issued+" "+tuple(["("+cases(i=>String(late.includes(i)),"false")+")",true,false,kind==="account"])+
      " "+cap+" quote host (fun _ => "+cases(i=>wire[i]??"(.ok [])","(.ok [])")+")) s");
    for(const {schedule,expected} of snapshots) {
      lines.push("#guard "+id+" "+schedule+" == "+expected);
      observations++;
    }
  }
  const plans=[
    {open:[2,0,1],release:[2,1,0]},
    {cap:2,open:[1,0,2],release:[0,2,1]},
    {cap:1,args:[words[1],words[1],words[0]],unique:[words[1],words[0]],open:[0,1],release:[1,0]},
    {args:[words[0],words[0]],unique:[words[0]]},
    {open:[1,2,0],release:[2,0,1],replies:[401,"honor-abort",503]},
    {open:[0,1,2],release:[0,2,1],replies:[401,503,"honor-abort"]},
    {open:[1,0],late:[2],release:[1,0],replies:["honor-abort",401,"ok"]},
    {cancel:true},{cancel:true,replies:["honor-abort","ok","ok"]},
    {pre:true,args:[],unique:[]},{pre:true,args:words,unique:[]},
    {args:[],unique:[]},{args:[words[0],words[0]],unique:[],limit:1},
    {args:["  "+String.fromCharCode(160)],unique:[]},
    {args:[words[1],"",words[1]],unique:[],limit:2},
  ];
  for(const plan of plans)for(const kind of ["api-key","account"])for(const secret of ["fixture-one","fixture-two"])
    await scenario(plan,kind,secret);
  fs.writeFileSync(path.join(out,"SearchBatchObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" offline batch histories; "+observations+" observations");
};
