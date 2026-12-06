// Run the stock transport and the lockfile-pinned Fetch in one process.
// Only reserved test origins are registered; the dispatcher has no real network.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
module.exports=async function compare({pi,out,agentDir,cwd,defaultLoadConfig,isEnabled,
  Connection,transport,registryToken,setSink,rows,string,opt,list}) {
  const u=require(require("./pi-transport-dependency.cjs")(pi,"undici"));
  const mock=new u.MockAgent();mock.disableNetConnect();
  const start="https://MCP.invalid:443/base",home=new URL(start);
  const alt="https://other.invalid",port="https://mcp.invalid:8443",scheme="http://mcp.invalid";
  const origins=[home.origin,alt,port,scheme];
  const target=url=>"⟨⟨"+[url.protocol,url.hostname,url.port].map(string).join(",")+"⟩,"+string(url.pathname+url.search)+"⟩";
  const global={sample:{url:start,auth:{provider:"local"},enabled:false}};
  const project={sample:{enabled:true}};
  fs.writeFileSync(path.join(agentDir,"mcp.json"),JSON.stringify({mcpServers:global}));
  fs.writeFileSync(path.join(cwd,".pi","mcp.json"),JSON.stringify({mcpServers:project}));
  const entry=defaultLoadConfig({cwd,isProjectTrusted:()=>true}).servers.find(e=>e.name==="sample");
  assert.ok(entry&&isEnabled({entry}));
  const lines=["import PiMcpRedirect","open HarnessSecurity HarnessSecurity.PiMcpAuthority HarnessSecurity.PiMcpRedirect",
    "private def table := PiMcpAuthority.load true "+rows(global,false,{})+" "+rows(project,true,global),
    "private def parse (s : String) := if s = "+string(start)+" then some "+string(home.href)+" else none",
    "private def parts (s : String) : Option PiRedirect.Target := if s = "+string(home.href)+" then some "+target(home)+" else none",
    'private def route : Route := ⟨'+string(start)+',"local"⟩',
    '#guard activeRoute table "sample" == some route'];
  const histories=[[],...([301,302,303,307,308].flatMap(code=>[
    [[code,"../path?x=1"]],[[code,alt+"/one"],[307,home.origin+"/back"]]])),
    [[307,"/one"],[308,port+"/two"],[302,"/three"],[303,home.origin+"/back"]],
    [[307,scheme+"/one"],[308,home.origin+"/back"]],
    [[308,"https://MCP.INVALID:443/canonical"],[301,"/last"]],
    Array.from({length:21},()=>[307,"/again"])];
  let active;
  async function receive(opts) {
    const url=new URL(opts.path,opts.origin),headers=new u.Headers(opts.headers);
    let body;
    if(opts.body!=null){
      if(typeof opts.body==="string"||opts.body instanceof Uint8Array)body=Buffer.from(opts.body);
      else {const chunks=[];for await(const c of opts.body)chunks.push(Buffer.from(c));body=Buffer.concat(chunks);}
    }
    active.seen.push([url,opts.method,headers.get("authorization"),body?.toString("utf8")]);
    const next=active.chain[active.seen.length-1];
    return {statusCode:next?next[0]:active.status,data:"",responseOptions:{headers:next?{location:next[1]}:{}}};
  }
  try {
    for(const origin of origins)mock.get(origin).intercept({path:/.*/,method:/.*/}).reply(receive).persist();
    let count=0;
    const firstOutside=new Map();
    for(const key of ["fixture-one","fixture-two  "])for(const op of ["post","stream","close"])for(const chain of histories) {
      let reads=0,fetches=0;
      const connection=new Connection({entry,cwd,providerToken:registryToken(async id=>{
        assert.equal(id,"local");reads++;return {auth:{apiKey:key}};
      })});
      const tr=transport(entry,cwd,connection.authProvider);
      const message={jsonrpc:"2.0",method:"notifications/progress",params:{label:"sample •"}};
      await tr.start();
      if(op==="close"){
        setSink(async()=>new Response(null,{status:202,headers:{"mcp-session-id":"fixture-session"}}));
        await tr.send(message);assert.equal(reads,1);
      }
      active={chain,seen:[],status:op==="stream"?405:op==="post"?202:204};
      setSink((url,init)=>{fetches++;return u.fetch(url,{...init,dispatcher:mock});});
      let failure;
      try {
        if(op==="post")await tr.send(message);
        else if(op==="stream")await tr.openSseStream(undefined);
        else await tr.close();
      } catch(e){failure=e;}
      if(chain.length>20&&op!=="close"){
        assert.match(String(failure?.cause),/redirect count exceeded/i);
      }else if(failure)throw failure;
      assert.equal(reads,1);assert.equal(fetches,1);
      assert.equal(active.seen.length,Math.min(21,chain.length+1));
      let location=home;
      const replies=chain.map(([status,to])=>{
        location=new URL(to,location);return "⟨"+status+",some "+target(location)+"⟩";
      });
      const reply="replies"+count,result="result"+count,trace="trace"+count;
      const reading="(.found "+opt(key)+" [])";
      const operation=op==="post"?"(.post "+string(JSON.stringify(message))+")":op==="stream"?".getStream":".close";
      const invoke=op==="close"?'closing route parse true false (some "fixture-session") ['+reading+']':
        'registryRequest table "sample" parse (fun id => if id = "local" then '+reading+' else .missing) false';
      lines.push("private def "+reply+" : List PiRedirect.Reply := "+list(replies,s=>s),
        "private def "+result+" := "+invoke,
        "private def "+trace+" := dispatches parts "+operation+" "+result+" "+reply);
      const observed=active.seen.map(([dst,verb,auth,body])=>"⟨"+[target(dst),string(verb),opt(auth),opt(body)].join(",")+"⟩");
      const exposed=active.seen.filter(v=>v[2]!==null).map(([dst,,auth])=>"("+target(dst)+","+string(auth)+")");
      lines.push("#guard "+trace+" == "+list(observed,s=>s),"#guard disclosed "+trace+" == "+list(exposed,s=>s));
      const outside=active.seen.filter(([dst])=>dst.origin!==home.origin)
        .map(([dst,method,auth,body])=>[dst.href,method,auth,body]);
      const sampleId=JSON.stringify([op,chain]);
      if(firstOutside.has(sampleId)) {
        const first=firstOutside.get(sampleId);
        assert.deepEqual(outside,first.outside);
        const origin="(⟨"+[home.protocol,home.hostname,home.port].map(string).join(",")+"⟩ : PiRedirect.Origin)";
        lines.push("#guard outside "+origin+" "+first.trace+" == outside "+origin+" "+trace);
      }else firstOutside.set(sampleId,{outside,trace});
      count++;
    }
    fs.writeFileSync(path.join(out,"PiMcpRedirectObservations.lean"),lines.join("\n")+"\n");
    console.log(count+" offline MCP Fetch chains; "+lines.filter(x=>x.startsWith("#guard")).length+" Lean comparisons");
  }finally{await mock.close();}
};
