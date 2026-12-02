// Real Markdown GET handler and formatter, with in-memory query/stat services.
const [compiler,dsh,out]=process.argv.slice(2);
const {literal,oracle}=require("./oracle.cjs");
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const check=oracle(out,"MarkdownObservations","MarkdownExport");
const tree=file("session-query/session-log-export/src/index.ts");
const format=load(file("session-query/session-log-export/src/markdown.ts").getFullText(),"formatSessionMarkdown");
const get=load(declarations(tree,["sessionMarkdownResponse","isSessionNotFound"]),"sessionMarkdownResponse",
  {brandString:s=>s,formatSessionMarkdown:format});
function failure(kind,detail) {
  if(kind==="plain") return {code:"SESSION_QUERY_SESSION_NOT_FOUND",message:detail};
  return Object.assign(Error(detail),{code:kind==="absent"?"SESSION_QUERY_SESSION_NOT_FOUND":"unavailable"});
}
function failureTerm(e) {
  return "(.error ⟨"+[e instanceof Error,"code" in e,literal(e.code),literal(e.message)].join(",")+"⟩)";
}
async function compare(id,service,read,stat,other) {
  const requests=[], url=new URL("https://local.invalid/export");
  if(id!==null) url.searchParams.set("sessionId",id);
  const titles=new Map([["A","First"],["B",other]]);
  const err=failure(read,"synthetic detail "+other),statErr=failure(stat,"metadata "+other);
  const query={readSession:async key=>{requests.push("session:"+key);
    if(read!=="ok") throw err;
    return {events:[{type:"session/title",data:{title:titles.get(key)}}]};}};
  const persistence={stat:async key=>{requests.push("stat:"+key);
    if(!["path","noPath"].includes(stat)) throw statErr;
    return stat==="path"?{location:{path:"fixture/"+key}}:undefined;}};
  const res=await get({get:k=>k==="sessionQuery"?(service?query:undefined):(stat==="off"?undefined:persistence)},new Request(url));
  const key=id===null?"none":"(some "+literal(id)+")";
  const snapshots=read==="ok"?'(fun k => .ok (if k = "A" then "First" else '+literal(other)+'))':"(fun _ => "+failureTerm(err)+")";
  let metadata="none";
  if(stat!=="off") {
    const body=stat==="path"?'(.ok (some ("fixture/" ++ k)))':stat==="noPath"?"(.ok none)":failureTerm(statErr);
    metadata="(some (fun k => "+body+"))";
  }
  const ticks=String.fromCharCode(96).repeat(3);
  const render='(fun (title : String) path => .ok ("# " ++ title ++ (match path with | none => "" | some p => '+
    '"\\n\\nSession file:\\n\\n'+ticks+'text\\n" ++ p ++ "\\n'+ticks+'") ++ "\\n"))';
  const term='(MarkdownExport.route '+key+' '+service+' '+snapshots+' '+metadata+' '+render+')';
  check.observe('('+term+'.1.map (fun e => match e with | .session s => "session:" ++ s | .stat s => "stat:" ++ s)).toArray',requests);
  check.observe(term+".2.status",res.status);
  check.observe('('+term+'.2.body.splitOn "\\n").toArray',(await res.text()).split("\n"));
}
(async()=>{
  for(const other of ["Second","Replaced"]) {
    for(const id of [null,"","A","B"]) await compare(id,false,"ok","off",other);
    for(const read of ["ok","absent","failed","plain"]) for(const stat of ["off","noPath","path","absent","failed"])
      for(const id of ["A","B"]) await compare(id,true,read,stat,other);
  }
  console.log("Recorded "+check.write()+" Markdown route observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
