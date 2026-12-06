// Call the pinned authorizeMcp and runFlow. Discovery and the token endpoint
// are local inputs. All provider methods and credential file updates are stock.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
module.exports = async function compare({file,functions,parser,errors,isObject,selectResource,Provider,
    store,filename,server,key,legacy,out,val,stateTerm}) {
  const flow = file("mcp/src/oauth/flow.ts");
  const href = new URL(server[1]).href;
  const discovery = {authorizationServerUrl:"https://issuer.invalid",authorizationServerMetadata:{
    token_endpoint:"https://issuer.invalid/token"}};
  const {runFlow} = functions(flow,["loopback","secureEndpoint","selectClientAuthMethod","applyClientAuthentication",
    "tokenRequest","refreshAuthorization","withScope","runFlow"],{...errors,...parser,isObject,selectResource,
    discoverOAuthServerInfo:async()=>discovery});
  const lines = ["import PiMcpRecovery","open HarnessSecurity.PiMcpRecovery HarnessSecurity.PiMcpOAuthStore HarnessSecurity.PiBody"];
  const guards = [];
  const read = () => JSON.parse(fs.readFileSync(filename,"utf8"));
  const persist = states => fs.writeFileSync(filename,JSON.stringify(states));
  const quoted = JSON.stringify;
  const target = "(keys "+quoted(server[0])+" "+quoted(href)+")";
  const cases = [];
  for (const code of ["invalid_grant","invalid_client","unauthorized_client","invalid_scope","server_error"]) {
    for (const change of ["same","new-client","new-grant","foreign","legacy","configured"]) {
      cases.push({code,change});
    }
  }
  for (const code of ["invalid_grant","invalid_client"]) {
    for (const retry of ["new-grant","new-error","document","different-reads"]) cases.push({code,retry});
  }
  cases.push({code:"invalid_client",documentOnly:true});
  for (const fail of ["client","tokens","discovery"]) cases.push({code:"invalid_client",fail});
  for (const between of ["before-load","before-save"]) cases.push({code:"unauthorized_client",between});
  let updates=0, postCount=0, retryCount=0;
  for (const [index,test] of cases.entries()) {
    const row = (id,refresh) => ({serverUrl:href,clientInformation:{client_id:id},discovery,
      tokens:{access_token:"access-"+id,refresh_token:refresh},tokensExpireAt:0,codeVerifier:"pending",oauthState:"state"});
    const initial = row("old","refresh-old");
    if (test.documentOnly) delete initial.clientInformation;
    const handle = store.forServer(...server);
    persist({[key]:initial,unrelated:{kept:1}});
    let firstResult,secondResult,reported,attempt=0,kind,slot,used,current,stage="first",retriedClient,retriedTokens,submitted;
    const actions=[], records=[];
    let rejectedSnapshot;
    const access = {...handle,load:()=>{
      if (kind) slot.load=read();
      return handle.load();
    },save:value=>{
      if (kind) {
        if (test.between==="before-save") persist({...read(),[key]:row("replacement","unused"),unrelated:{kept:2}});
        slot.save=read();
        if (kind===test.fail) {
          rejectedSnapshot=slot.save;
          throw Error("synthetic rejected cleanup");
        }
      }
      handle.save(value);
      if (kind) slot.after=read();
    }};
    const configured = test.change==="configured" ? "fixed" : undefined;
    const doc = test.retry==="document" || Boolean(test.documentOnly);
    const provider = new Provider({serverUrl:href,redirectUrl:"http://localhost/cb",clientMetadata:{},store:access,
      clientId:configured,clientMetadataDocument:doc ? ()=>({url:"https://doc.invalid/client",redirectUrl:"http://localhost/cb"}) : undefined});
    const getClient=provider.clientInformation.bind(provider), tokens=provider.tokens.bind(provider);
    provider.clientInformation=async()=>{
      const snapshot=read(), result=await getClient();
      if (stage==="first") used=result?.client_id;
      if (stage==="handler") current={snapshot,id:result?.client_id};
      if (stage==="retry") {
        retriedClient=snapshot;
        if (test.retry==="different-reads") handle.save(row("last","refresh-final"));
      }
      return result;
    };
    provider.tokens=async()=>{
      if (stage==="retry") retriedTokens=read();
      return tokens();
    };
    const invalidate=provider.invalidateCredentials.bind(provider);
    provider.invalidateCredentials=async name=>{
      actions.push(name);
      if (test.between==="before-load" && name==="tokens") handle.save({...initial,oauthState:"pending-new",codeVerifier:"verifier-new"});
      kind=name; slot={kind};
      try { await invalidate(name); records.push(slot); }
      finally {kind=undefined;}
    };
    const wrapped=async (p,opts,use)=>{
      attempt++;
      assert.ok(attempt<=2);
      if (attempt===2) {
        retryCount++; stage="retry";
        if (test.retry) {
          const newer=row("second","refresh-second");
          if (doc) delete newer.clientInformation;
          handle.save(newer);
        }
      }
      try {
        const result=await runFlow(p,opts,use);
        if (attempt===1) firstResult=result; else secondResult=result;
        return result;
      } catch(e) {
        if (attempt===1) { firstResult=e; assert.equal(use.storedClientId,used); }
        else secondResult=e;
        throw e;
      }
      finally {if (attempt===1) stage="handler";}
    };
    const {authorizeMcp}=functions(flow,["authorizeMcp"],{...errors,runFlow:wrapped});
    const fetch=async(url,init)=>{
      assert.equal(url.href,"https://issuer.invalid/token");
      if (attempt===2) {
        assert.equal(submitted,undefined);
        submitted=init.body.get("refresh_token"); postCount++;
        return Response.json(test.retry==="new-error" ? {error:"invalid_client"} :
          {access_token:"renewed",token_type:"Bearer"});
      }
      assert.equal(init.body.get("refresh_token"),"refresh-old");
      if (["new-client","new-grant","configured","foreign","legacy"].includes(test.change)) {
        const newRow=row(test.change==="new-grant" ? "old" : "new","refresh-new");
        if (test.change==="foreign") newRow.serverUrl="https://another.invalid/";
        if (test.change==="legacy") persist({[legacy]:newRow,unrelated:read().unrelated});
        else handle.save(newRow);
      }
      return Response.json({error:test.code},{status:400});
    };
    try { reported=await authorizeMcp(provider,{serverUrl:href,fetch,refreshOnly:true}); }
    catch(e) {reported=e;assert.ok(e instanceof errors.OAuthError || e.message==="synthetic rejected cleanup",String(e));}
    const prefix="r"+index, projected=prefix+"Plan";
    if (current) {
      const source="clientId "+(configured ? '(some '+val({client_id:configured})+')' : "none")+" "+
        quoted(href)+" "+target+" "+stateTerm(current.snapshot);
      guards.push("#guard ("+source+").scalarEq "+val(current.id));
    }
    lines.push("private def "+projected+" := recovery true "+quoted(test.code)+" true "+val(used)+" "+val(current?.id));
    const ok=test.fail ? "(fun k => k != "+quoted(test.fail)+")" : "(fun _ => true)";
    const completed=records.map(r=>r.kind);
    guards.push("#guard trace "+ok+" "+projected+" == (⟨"+JSON.stringify(completed)+","+String(attempt===2)+"⟩ : Trace)");
    function outcome(result) {
      if (result==="AUTHORIZED") return ".authorized";
      if (result==="REDIRECT") return ".redirect";
      if (result instanceof errors.OAuthError) return "(.error true "+quoted(result.code)+")";
      assert.equal(result.message,"synthetic rejected cleanup");
      return '(.error false "cleanup")';
    }
    guards.push("#guard finish "+outcome(firstResult)+" "+outcome(secondResult??"REDIRECT")+
      ' (.error false "cleanup") '+val(used)+" "+val(current?.id)+" true "+ok+
      " == ("+attempt+","+outcome(reported)+")");
    if (test.fail) assert.deepEqual(read(),rejectedSnapshot);
    assert.deepEqual(actions,test.fail ? [...completed,test.fail] : completed);
    for (const record of records) {
      const d="update"+updates++;
      lines.push("private def "+d+" := clear "+quoted(record.kind)+" "+quoted(href)+" "+target+" "+
        stateTerm(record.load)+" "+stateTerm(record.save));
      assert.ok(Object.keys(record.after).every(q=>[key,legacy,"unrelated"].includes(q)));
      for (const q of [key,legacy,"unrelated"]) guards.push("#guard (present ("+d+" "+quoted(q)+"), ("+
        d+" "+quoted(q)+").json) == ("+Object.hasOwn(record.after,q)+", ("+val(record.after[q])+" : Value).json)");
    }
    if (attempt===2) {
      assert.ok(retriedClient);
      const conf=configured ? "(some "+val({client_id:configured})+")" : "none";
      guards.push("#guard ((client "+conf+" "+quoted(href)+" "+target+" "+stateTerm(retriedClient)+").truth || "+
        doc+") == "+Boolean(retriedTokens));
      const retry="retryGrant "+quoted(href)+" "+target+" "+conf+" "+doc+" "+stateTerm(retriedClient)+" "+
        stateTerm(retriedTokens??{});
      guards.push("#guard ("+retry+").map Value.json == "+(submitted===undefined ? "none" : "(some ("+val(submitted)+" : Value).json)"));
    }
  }
  fs.writeFileSync(path.join(out,"PiMcpRecoveryObservations.lean"),[...lines,...guards].join("\n")+"\n");
  console.log(cases.length+" recovery scenarios; "+updates+" completed invalidations; "+retryCount+" retries; "+
    postCount+" retry token requests; "+guards.length+" Lean comparisons");
};
