// Reopen bytes written by the original login flow using an empty local provider.
// Observe the Request that actually reaches Node Fetch's offline dispatcher.
const fs=require("node:fs/promises");
const assert=require("node:assert/strict");
const {oracle,literal:L}=require("./oracle.cjs");
const {graph}=require("./credential-record-file-compare.cjs");
module.exports=function accountUse({compiler,dsh,out,z,KEY,Local,environment,yaml}) {
  const u=require(require("./pi-transport-dependency.cjs")(process.env.PI_ROOT,"undici"));
  const platform="https://platform.deepseek.com", harness="https://harness.deepseek.com";
  const defs=["open SignInAccountUse CredentialRecordFile",
    'private def showRequest (p : AccountRoute.Request × String) := #[p.1.route.target,p.1.route.verb,p.1.credential.1,p.2]',
    'private def nativeUnits (s : String) := (nativeHeader s).toList.map (fun v => (v.toList.map Char.toNat).toArray) |>.toArray',
    'private def args : AccountRoute.Arguments := ⟨"note/1","note%2F1","click"⟩'];
  const layout=oracle(out,"GrantYamlLoginObservations","GrantYamlDocument",[
    "open GrantYaml GrantYamlDocument","set_option maxRecDepth 20000",
    'private def publicPacket (p : AccountRoute.Request × String) := #[p.1.route.target,p.1.route.verb,p.1.credential.1,p.2]',
    'private def note : AccountRoute.Arguments := ⟨"note/1","note%2F1","click"⟩',
  ]);
  const proof=oracle(out,"SignInAccountUseObservations","SignInAccountUse",defs);
  const client={version:"1",locale:"en-US",timezoneOffsetSeconds:0};
  const ops={profile:"getProfile",balance:"getBalance",list:"getNotifications",content:"getNotificationContent",event:"reportNotificationEvent",logout:"signOut"};
  const results={profile:{id:"u"},balance:{normal_wallets:[],bonus_wallets:[]},list:{next_poll_after:10,notifications:[]},
    content:{id:"note/1",created_at:"2025-01-01T00:00:00Z",display_until:null,title:"fixture",body:"message",actions:[]},event:{acked:true},logout:{}};
  let dispatch, checked=0;
  const {cls,protocol}=require("./account-route-fixture.cjs")({compiler,dsh,z,key:KEY,fetch:(url,init)=>dispatch(url,init),
    logger:{error(){}},delay:async()=>{}});
  function open(filename){
    return Object.assign(new Local(),{spec:{filename},text:undefined,values:new Map(),records:new Map(),closed:false,
      operations:Promise.resolve(),ctx:{get:()=>environment,logger:{warn(){}}},notifyUpdated(){},notifyRecordUpdated(){}});
  }
  function account(local) {
    return Object.assign(new cls(),{ctx:{credentials:local},origin:platform,harnessOrigin:harness,inferenceOrigin:"https://api.deepseek.com",signedOut:new AbortController(),
        detailsLifetime:new AbortController(),logoutLifetime:new AbortController(),revocations:new Set(),
        closed:false,platform:null,accountRequestHeaders:{},requestHeaders:{},requestTimeout:30000,balanceTimeout:30000,
        logoutPolicy:{maxRetries:5,delayMs:1,requestTimeoutMs:30000},getState:()=>({}),publishSignedOut(){},changed(){}});
  }
  const logout=require("./grant-logout-compare.cjs")({compiler,dsh,out,open,account,client,ops,KEY,u,platform,
    connect:mock=>{dispatch=(url,init)=>fetch(url,{...init,dispatcher:mock});}});
  async function sample(filename,productionBytes,opList,fromLogin=false) {
    const records=yaml.parseDocument(productionBytes,{uniqueKeys:true}).toJS().records;
    const g=graph(records), name="coldHeap"+checked++;
    defs.push("private def "+name+" : Heap "+g.size+" := "+g.heap);
    for(const op of opList) {
      // Local sign-out removes the record. Give each operation an identical disk image.
      const isolated=filename+"."+name+"."+op;
      await fs.writeFile(isolated,productionBytes,{mode:0o600});
      const local=open(isolated), seen=[],mock=new u.MockAgent();
      mock.disableNetConnect();
      for(const destination of [platform,harness]) mock.get(destination).intercept({path:/.*/,method:/.*/}).reply(opts=>{
        const headers=new Headers(opts.headers);
        assert.equal(headers.has("x-dsh-auth-token"),true);
        seen.push([new URL(opts.path,opts.origin).href,opts.method,"x-dsh-auth-token",headers.get("x-dsh-auth-token")]);
        return {statusCode:200,data:JSON.stringify({code:0,data:{biz_code:0,biz_data:results[op]}})};
      });
      dispatch=(url,init)=>fetch(url,{...init,dispatcher:mock});
      const p=account(local);
      try {
        await local.refresh();
        try {await p[ops[op]](...(op==="content"?["note/1",client]:op==="event"?["note/1","click",client]:[client]));}
        catch(e){assert.ok(e instanceof protocol.PlatformAuthError,e.stack);}
        await Promise.all(p.revocations);
        proof.observe("((wireCall "+name+' (fun _ => "") "fixture.yaml" '+g.start+" ."+op+
          " args true).map showRequest).toList.toArray",seen);
        if(fromLogin) layout.observe("((accountRequest defaultTag "+JSON.stringify(productionBytes)+" ."+op+
          " note true).map publicPacket).toList.toArray",seen);
        if(op==="logout" && seen.length) {
          const reopened=open(isolated);
          await reopened.refresh();
          assert.equal(await reopened.readRecord(KEY),undefined);
        }
      } finally {await mock.close();}
    }
  }
  async function check(filename,token) {
    const bytes=await fs.readFile(filename,"utf8");
    const records=yaml.parse(bytes).records;
    const id=records["deepseek-account-platform/device"].payload.id;
    layout.observe('((document defaultTag '+L(id)+' '+L(token)+').splitOn "\\n").toArray',bytes.split("\n"));
    layout.observe("((readDocument defaultTag "+JSON.stringify(bytes)+").map (fun p => #[p.1,p.2])).toList.toArray",
      [[id,records[KEY].payload.token]]);
    await logout.check(filename,bytes);
    await sample(filename,bytes,Object.keys(ops),true);
    if(checked===1) {
      for(const change of [
        records=>{records[KEY].payload.issuer=harness;},
        records=>{records[KEY].payload.version=2;},
        records=>{records[KEY].payload.token="";},
        records=>{records[KEY].payload.token=" trimmed\t";},
        records=>{records[KEY].payload.token=" \t";},
        records=>{records[KEY].payload.token="a\nb";},
        records=>{records["other/entry"]=records[KEY];delete records[KEY];},
        records=>{records["other/entry"]={kind:"invalid"};},
        records=>{records[KEY]={kind:"api-key",key:"other"};},
      ]) {
        const doc=yaml.parse(bytes);change(doc.records);
        await sample(filename,yaml.stringify(doc),Object.keys(ops));
      }
    }
    proof.observe("(nativeHeader "+L(token)+").toList.toArray",
      [new Request(platform,{headers:{"x-dsh-auth-token":token}}).headers.get("x-dsh-auth-token")]);
  }
  // Observe ByteString conversion and both trim ends without embedding
  // control characters in Lean source or in console diagnostics.
  const chars=[...Array.from({length:94},(_,i)=>i+33),0,1,8,9,10,13,31,32,127,128,255,256,0x1f600];
  for(const n of chars) {
    const layouts=n>=33 && n<=126?[[n]]:[[n],[n,65],[65,n],[65,n,66]];
    for(const units of layouts) {
      let result=[];
      try {
        const value=new Request(platform,{headers:{"x-dsh-auth-token":String.fromCodePoint(...units)}}).headers.get("x-dsh-auth-token");
        result=[[...value].map(c=>c.codePointAt(0))];
      } catch(e){assert.ok(e instanceof TypeError);}
      const input="(String.ofList ["+units.map(c=>"(Char.ofNat "+c+")").join(",")+"])";
      proof.observe("nativeUnits "+input,result);
    }
  }
  return {check,write(){logout.write();console.log("Fresh login YAML:",layout.write(),"observations");return proof.write();}};
};
