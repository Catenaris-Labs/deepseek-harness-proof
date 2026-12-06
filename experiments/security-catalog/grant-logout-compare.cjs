// Reopen the actual file after signOut and observe only offline native Fetch
// dispatches. Hooks model host exceptions and ordinary second-writer changes.
const fs = require("node:fs/promises");
const assert = require("node:assert/strict");
const { oracle } = require("./oracle.cjs");

module.exports = function logoutChecks({compiler, dsh, out, open, account, client, ops, KEY, u, platform, connect}) {
  const {file, methods, load, declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const names = ["LEGAL_API_KEY","normalizeApiKey"];
  const keyHelpers = load(declarations(file("credentials/credentials/src/api-key.ts"),names), "({"+names.join(",")+"})");
  let apiKey;
  const inference = "https://api.deepseek.com";
  const Auth = methods(file("account/deepseek-auth/src/index.ts"),
    ["order","routeKind","candidate","candidates","authorize","apiKey","account"], {
      ...keyHelpers, DEEPSEEK_API_KEY:"DEEPSEEK_API_KEY",
      resolveCredentialRef:async (_ctx,ref) => {assert.equal(ref,"MODEL_KEY"); return apiKey;},
    });
  function authorizer(fresh, service = account(fresh)) {
    return Object.assign(new Auth(),{ctx:{get:name => name === "deepseekAccount" ? service : undefined},
      connections:new Map(["account","api-key"].map(kind => [kind,{
        route:kind, connection:() => ({baseURL:inference,reference:"MODEL_KEY"})}]))});
  }
  const defs = [
    "open GrantLogout GrantYaml GrantYamlDocument",
    "set_option maxRecDepth 20000",
    "private def disk : SecretFile.Host := ⟨true,some ⟨[1,2,3,4,5,6],rfl⟩,true,false,fun _ => none,true⟩",
    "private def packet (r : AccountRoute.Request) := #[r.route.target,r.route.verb,r.credential.1,r.credential.2]",
    "private def inferBase := "+JSON.stringify(inference),
    'private def grantFields (file billing : String) (key : Bool) := Id.run do',
    '  let s : Authorization.Stores := ⟨fun _ => if key then .grant "independent-key" else .absent,⟨true,false,false,inferBase,AccountRoute.platform,.absent⟩,fun _ => false⟩',
    '  let r : Authorization.Request := ⟨.path "/v1/messages",billing,"account",#["account","api-key"],["authorization","x-api-key"]⟩',
    '  let chosen := Authorization.authorize (fun _ => some ⟨inferBase,"","","api.deepseek.com"⟩) (fun _ => some ⟨inferBase,"MODEL_KEY"⟩) r (coldStores s file)',
    '  match chosen.outcome with',
    '  | .grant g => return #[g.target.kind,g.target.endpoint] ++ (g.headers.flatMap (fun (k,v) => [k,v])).toArray',
    '  | .absent => return #[]',
    '  | .failed e => return #[e]',
  ];
  const proof = oracle(out,"GrantLogoutObservations","GrantLogout",defs);
  const cases = ["success","retry","exhaust","already-deleted","new-login","before-read","after-rename","closed","signed-out"];
  const flight = require("./account-flight-compare.cjs")({compiler,dsh,out,open,account,authorizer,client,u,platform,connect});
  const tasks = require("./account-tasks-compare.cjs")({compiler,dsh,out});
  const catalog = require("./catalog-flight-compare.cjs")({compiler,dsh,out,open,account,authorizer,client,u,platform,connect});
  async function exerciseFileLogout(filename,bytes) {
    let sequence=0;
    const signout=async (notify,postFailure)=>{
      const path=filename+".turn-evidence."+(++sequence);
      await fs.writeFile(path,bytes,{mode:0o600});
      const local=open(path);await local.refresh();
      const svc=account(local),signal=svc.signedOut.signal;
      svc.ctx.emit=key=>{assert.equal(key,"deepseek-account/signed-out");notify();};
      if(postFailure)local.notifyRecordUpdated=()=>{if(!local.records.has(KEY))throw Error("fixture post-rename");};
      const mock=new u.MockAgent();mock.disableNetConnect();connect(mock);
      mock.get(platform).intercept({path:/.*/,method:"POST"}).reply(200,{code:0,data:{biz_code:0,biz_data:{}}});
      try{
        if(postFailure)await assert.rejects(svc.signOut(client),/fixture post-rename/);
        else await svc.signOut(client);
        await Promise.all(svc.revocations);
        const fresh=open(path);await fresh.refresh();assert.equal(await fresh.readRecord(KEY),undefined);
        assert.equal(signal.aborted,!postFailure);
      }finally{await mock.close();}
    };
    await require("./turn-evidence-compare.cjs")({compiler,dsh,out,signout});
    assert.equal(sequence,6);
    await require("./write-cancel-compare.cjs")({compiler,dsh,out,signout});
    assert.equal(sequence,18);
  }
  let runs = 0;
  async function check(filename, bytes) {
    if (runs === 0) {apiKey = "independent-key"; await exerciseFileLogout(filename,bytes); await tasks.run(); await flight.check(filename,bytes); await catalog.check(filename,bytes);}
    for (const mode of cases) {
      const file = filename + ".logout." + mode;
      await fs.writeFile(file,bytes,{mode:0o600});
      const local = open(file);
      await local.refresh();
      if (mode === "signed-out") await local.deleteRecord(KEY);
      const p = account(local);
      let notified = false;
      p.ctx.emit = name => {assert.equal(name,"deepseek-account/signed-out"); notified=true;};
      const inspectTasks = tasks.attachToLogout(p);
      const captured = await fs.readFile(file,"utf8");
      let locked = captured;
      const oldDelete = local.deleteRecord.bind(local);
      local.deleteRecord = async key => {
        if (mode === "already-deleted" || mode === "new-login") {
          const other = open(file);
          await other.refresh();
          if (mode === "already-deleted") await other.deleteRecord(key);
          else await other.modifyRecord(key, r => ({...r,payload:{...r.payload,token:"later-login"}}));
          locked = await fs.readFile(file,"utf8");
        }
        if (mode === "before-read") local.reconcileFromDisk = async () => {throw Error("fixture read");};
        local.notifyRecordUpdated = () => {
          if (!local.records.has(key) && mode === "after-rename") throw Error("fixture post-rename");
          if (mode === "closed") p.closed = true;
        };
        await oldDelete(key);
      };
      const seen = [];
      const mock = new u.MockAgent();
      mock.disableNetConnect();
      let dispatches = 0;
      const originalDispatch = mock.dispatch.bind(mock);
      mock.dispatch = (...args) => {dispatches++; return originalDispatch(...args);};
      mock.get(platform).intercept({path:/.*/,method:/.*/}).reply(opts => {
        const name="x-dsh-auth-token", value=new Headers(opts.headers).get(name);
        seen.push([new URL(opts.path,opts.origin).href,opts.method,name,value]);
        const fail = mode === "exhaust" || (mode === "retry" && seen.length < 3);
        return {statusCode:fail?503:200,data:JSON.stringify({code:0,data:{biz_code:0,biz_data:{}}})};
      }).persist();
      connect(mock);
      try {
        let returned = true;
        try {await p.signOut(client);} catch (e) {
          assert.match(e.message,/fixture (read|post-rename)/);
          returned = false;
        }
        await Promise.all(p.revocations);
        const final = await fs.readFile(file,"utf8");
        const fresh = open(file);
        await fresh.refresh();
        const device = (await fresh.readRecord("deepseek-account-platform/device")).payload.id;
        const grant = await fresh.readRecord(KEY);
        const token = grant ? [grant.payload.token] : [];
        const suite = "case" + runs++;
        const result = suite + "Out";
        const flag = v => String(v);
        const ready = flag(mode !== "before-read"), after = flag(mode !== "after-rename"), live = flag(mode !== "closed");
        const attempts = mode === "exhaust" ? Array(9).fill(false) : mode === "retry" ? [false,false,true] : [true];
        defs.push("private def "+suite+"In := "+JSON.stringify(captured),
          "private def "+suite+"Locked := "+JSON.stringify(locked),
          "private def "+result+" := signOut "+suite+"In "+suite+'Locked "parent" "file" '+
          [ready,true,after,true,live,"disk"].join(" ")+" ["+attempts.map(ok=>"⟨true,"+ok+"⟩").join(",")+"]");
        proof.observe("("+result+'.1.splitOn "\\n").toArray',final.split("\n"));
        proof.observe("("+result+".2.map packet).toArray",seen);
        proof.observe("((coldRead "+result+".1).map (fun pair => #[pair.1] ++ pair.2.toList.toArray)).toList.toArray",
          [[device,...token]]);
        flight.notice({captured,locked,ready,after,notified});
        inspectTasks({captured,locked,ready,after});
        if (mode !== "signed-out") proof.observe('(removeLocal '+suite+'Locked "parent" "file" '+ready+" true "+after+" true disk).returned",returned);
        const auth = authorizer(fresh);
        for (const billing of ["account","auto","api-key"]) {
          for (const enabled of [false,true]) {
            apiKey = enabled ? "independent-key" : undefined;
            const result = await auth.authorize({consumer:"fixture", route:"account", billing,
              accepts:["account","api-key"], destination:{path:"/v1/messages"},apiKeyHeaders:["authorization","x-api-key"]});
            const fields = result ? [result.kind,result.endpoint,...Object.entries(result.headers).flat()] : [];
            proof.observe("grantFields "+suite+"Out.1 "+JSON.stringify(billing)+" "+enabled,fields);
          }
        }
        if (!grant) {
          // All six entry points run against a newly opened signed-out provider.
          for (const [key,method] of Object.entries(ops)) {
            const freshAccount = account(fresh);
            const before = dispatches;
            await freshAccount[method](...(key==="content"?["notice",client]:key==="event"?["notice","click",client]:[client]));
            await Promise.all(freshAccount.revocations);
            proof.observe("(accountRequest defaultTag "+result+".1 ."+key+" {} true).isSome",dispatches>before);
          }
        }
      } finally {await mock.close();}
    }
  }
  return {check,write() {tasks.write(); catalog.write(); flight.write(); console.log("Local logout:",runs,"runs,",proof.write(),"observations");}};
};
