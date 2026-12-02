// Default Web bundle, synthetic session metadata, no index or disk I/O.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {literal,oracle} = require("./oracle.cjs");
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const observe = oracle(out,"WebSearchObservations","WebSearch");
class SessionQueryError extends Error {
  constructor(message,code) {super(message);this.code=code;}
}
class RemoteError extends Error {
  constructor(code,message) {super(message);this.code=code;}
}
const sql=file("session-query/session-query-sqlite/src/index.ts");
const Sql=methods(sql,["_assertSearchEnabled","searchSessions"],{SessionQueryError,
  normalizeSessionRequest:() => {throw Error("unexpected content query");}});
const list=file("api/session-controller/src/list.ts");
const normalizeSearchQuery=load(declarations(list,["SESSION_SEARCH_QUERY_MAX_CHARS","normalizeSearchQuery"]),"normalizeSearchQuery",{RemoteError});
const ListService=methods(list,["search"],{SessionQueryError,RemoteError,normalizeSearchQuery,
  SESSION_SEARCH_RESULT_LIMIT:10,SEARCH_PROVIDER_CALL_LIMIT:10});
const profile=require("node:fs").readFileSync(require("node:path").join(dsh,"packages/bundle/web-app/cordis.patch.yml"),"utf8");
const stockMode=profile.match(/^- id: session-query-sqlite\n  config:\n    path: ':memory:'\n    openAt: ([\w-]+)$/m)[1];
(async()=>{
  for (const paths of [[],[null],[null,null],["work"],[null,"work"],["","work"],["work","work",null]]) {
    for (const contents of [[],["first"],["second","third"]]) {
      const provider=new Sql(),svc=new ListService();
      provider.config={openAt:stockMode};
      provider.listSessions=async()=>paths.map((cwd,i)=>({header:{id:String(i),...(cwd===null?{}:{cwd})}}));
      let queried=false;
      provider._querySessions=()=>{queried=true;return contents;};
      svc.ctx={get:id=>{assert.equal(id,"sessionQuery");return provider;}};
      let result;
      try {
        const page=await svc.search(" question ",new AbortController().signal);
        assert.deepEqual(page,{items:[],hasMore:false});
        result="page";
      } catch(e) {
        assert.ok(e instanceof RemoteError);
        assert.equal(e.code,"gateway/internal");
        assert.ok(e.message.includes('openAt "never"'));
        result="internal";
      }
      const cwds="["+paths.map(x=>x===null?"none":"some "+literal(x)).join(",")+"]";
      const data="[" + contents.map(literal).join(",") + "]";
      const term="(WebSearch.search webSearchOpenAt "+cwds+" (fun _ => WebSearch.Result.page ("+data+" : List String) false))";
      observe.observe(term+".1",queried);
      observe.observe('(match '+term+'.2 with | .internalError => "internal" | .page [] false => "page" | .page _ _ => "other")',result);
    }
  }
  console.log("Recorded "+observe.write()+" default Web search observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
