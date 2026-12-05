// Observe the pinned Fetch implementation at its dispatcher, using a local
// mock and only synthetic sessions. runShare executes the normal /share path.
const assert = require("node:assert/strict");
const fs = require("node:fs"), path = require("node:path");
const {literal} = require("./oracle.cjs");
module.exports = async function compare(compiler,pi,out,runShare) {
  const u = require(require("./pi-transport-dependency.cjs")(pi,"undici"));
  const mock = new u.MockAgent();
  mock.disableNetConnect();
  const lines = ["import PiShareTransport","open HarnessSecurity HarnessSecurity.PiShare HarnessSecurity.PiShareTransport",
    "private def fields (h : PiRedirect.Hop) := (h.target, h.verb, h.auth, h.body.isSome)"];
  const target = u => "⟨⟨"+[u.protocol,u.hostname,u.port].map(literal).join(",")+"⟩,"+literal(u.pathname+u.search)+"⟩";
  const opt = v => v == null ? "none" : "(some "+literal(v)+")";
  const list = xs => "["+xs.join(",")+"]";
  const saved = u.getGlobalDispatcher();
  u.setGlobalDispatcher(mock);
  const same = "/artifacts/confirmed", other = "https://observer.invalid/done";
  const cases = [
    [], [[301,same]], [[302,same]], [[303,same]], [[307,same]], [[308,same]],
    [[307,same],[303,other],[308,same]], [[302,other]], [[302,undefined]],
    Array.from({length:21},()=>[307,same])
  ];
  let active;
  try {
    async function receive(opts) {
      const ctx=active, current=new URL(opts.path,opts.origin), headers=new Headers(opts.headers);
      const index=ctx.seen.length;
      let bytes;
      if(opts.body != null){
        if(Buffer.isBuffer(opts.body)||typeof opts.body==="string"||opts.body instanceof Uint8Array)
          bytes=Buffer.from(opts.body);
        else {const chunks=[];for await(const chunk of opts.body)chunks.push(Buffer.from(chunk));bytes=Buffer.concat(chunks);}
      }
      ctx.seen.push({current,method:opts.method,auth:headers.get("authorization"),bytes});
      const next=ctx.chain[index];
      const statusCode=next?next[0]:200, responseHeaders={"content-type":"application/json"};
      if(next?.[1])responseHeaders.location=next[1];
      return {statusCode,data:JSON.stringify({artifact:{canonical_url:"fixture-result"}}),responseOptions:{headers:responseHeaders}};
    }
    for(const origin of ["https://radius.pi.dev",new URL(other).origin])
      mock.get(origin).intercept({path:/.*/,method:/.*/}).reply(receive).persist();
    let checks=0;
    const samples=[
      {key:"fixture-token",chains:cases}, {key:"second-token  ",chains:cases},
      {key:"invalid-λ",chains:[[]]}, {key:"fixture-token",replace:Buffer.from([0,255,195,40]),chains:[[[307,same]]]},
      {key:"fixture-token",replace:Buffer.alloc(0),chains:[[[308,same]]]}
    ];
    for(const {key,replace,chains} of samples){
      for(const chain of chains){
        active={chain,seen:[]};
        let start;
        const result=await runShare(key,async (url,init)=>{
          start=url;return u.fetch(url,init);
        },replace);
        assert.ok(start&&Buffer.isBuffer(result.post));
        const {seen}=active;
        assert.equal(seen.length,key==="invalid-λ"?0:Math.min(21,1+chain.filter(x=>x[1]!==undefined).length));
        const replies=[];let location=start;
        for(const [code,dst] of chain){
          const next=dst===undefined?undefined:new URL(dst,location);
          replies.push("⟨"+code+","+(next?"some "+target(next):"none")+"⟩");
          if(next)location=next;
        }
        const n="run"+checks;
        lines.push("private def "+n+"Body : List UInt8 := "+list([...result.post]),
          "private def "+n+"Post := post "+literal(key)+" "+n+"Body",
          "private def "+n+"Replies : List PiRedirect.Reply := "+list(replies));
        const args=n+"Post Pure.piRedirectLimit.toNat "+n+"Replies";
        const expected=seen.map(row=>"("+[target(row.current),literal(row.method),opt(row.auth),row.bytes!==undefined].join(",")+")");
        const files=[];
        for(const row of seen)if(row.bytes!==undefined){
          assert.deepEqual(row.bytes,result.post);
          files.push("("+target(row.current)+","+n+"Body)");
        }
        lines.push("#guard (trace "+args+").map fields == "+list(expected),
          "#guard payloads "+args+" == "+list(files));
        checks+=2;
      }
    }
    fs.writeFileSync(path.join(out,"PiShareTransportObservations.lean"),lines.join("\n")+"\n");
    console.log("Pi share dispatcher observations:",checks);
  } finally {u.setGlobalDispatcher(saved);await mock.close();}
};
