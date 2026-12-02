// Exercise synchronous verifier callbacks, their registration lifetimes, and
// the web authorization hook without starting a listener or using credentials.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle}=require("./oracle.cjs");
const regTree=file("client/connection/src/authentication.ts");
const hookTree=file("client/connection/src/rpc-host.ts");
const token=file("host/authentication-token/src/index.ts");
const classNamed=(tree,name)=>only(tree,n=>ts.isClassDeclaration(n)&&n.name.text===name);
class Service {constructor(ctx){this.ctx=ctx;}}
const Registry=load(classNamed(regTree,"ConnectionAuthentication").getText(),"ConnectionAuthentication",{Service});
const hook=only(hookTree,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0]?.text==="webserver/authorize").arguments[1];
const install=load("function install(){return "+hook.getText()+"}","install");
const Web=methods(file("host/webserver/src/index.ts"),["authPolicy","authorize"]);
const provider=only(token,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.connection.authentication.register").arguments[0];
const tokenLookup=load("function select(ctx,auth,peer,apiPeers){return ("+provider.getText()+")}","select");
const terms=["open HostAdmission","private def observeDelivery : Option (Option Peer) → List Nat | none => [0] | some none => [1] | some (some p) => [2,p]","private def observeWeb : Web → List Nat | .allow none => [0] | .allow (some p) => [1,p] | .deny n => [2,n]"];
const test=oracle(out,"HostAdmissionObservations","HostAdmission",terms);
const life=(v="")=>"⟨"+["disposed","ownerGone","aborted","destroyed"].map(k=>String(k===v)).join(",")+"⟩";
const empty={result:"absent"},fail={result:"failed"},ok={result:"returned"};
const histories=[[],[empty],[fail],[ok],[fail,ok],[ok,fail],[ok,ok],
  [{...ok,peerDead:true},ok],[{...ok,removeSelf:true},ok],
  [{...fail,removeNext:true},ok,ok],[{...empty,add:true}],[{...empty,add:true},ok],
  [{...ok,removeSelf:true}],[{...ok,stop:"aborted"},ok],[{...ok,stop:"destroyed"},ok],
  [{...ok,stop:"disposed"},ok],[{...fail,stop:"ownerGone"},ok]];
function scenario(history,policy,trusted,initial,dieAtHost) {
  const request={url:new URL("http://fixture.invalid/"),signal:{aborted:false},socket:{destroyed:false}};
  const owner={fiber:{uid:0},logger:{warn(){}},effect:f=>f()};
  const reg=new Registry(owner), undo=[], peers=history.map(h=>({id:"same-label",signal:{aborted:!!h.peerDead}}));
  function stop(reason){
    if(reason==="disposed")reg.disposed=true;
    if(reason==="ownerGone")owner.fiber.uid=null;
    if(reason==="aborted")request.signal.aborted=true;
    if(reason==="destroyed")request.socket.destroyed=true;
  }
  history.forEach((h,i)=>{
    undo.push(reg.register({authenticate:facts=>{
      assert.equal(facts.url,request.url.href);
      if(h.removeSelf)undo[i]();
      if(h.removeNext)undo[i+1]();
      if(h.add)reg.register({authenticate:()=>{throw Error("new registration invoked within old snapshot");}});
      stop(h.stop);
      if(h.result==="failed")throw Error("fixture verifier unavailable");
      return h.result==="returned"?peers[i]:undefined;
    }}));
  });
  stop(initial);
  const authorize=install.call({isTrustedRequest:()=>trusted,authentication:reg});
  const web=new Web();
  web.ctx={bail:(_self,channel,r,p)=>{
    assert.equal(channel,"webserver/authorize");
    const answer=authorize(r,p);
    if(answer.peer&&dieAtHost)answer.peer.signal.aborted=true;
    return answer;
  }};
  const result=web.authorize(request,policy);
  const expected=result.kind==="deny"?[2,result.status]:result.peer===undefined?[0]:[1,peers.indexOf(result.peer)];
  assert.ok(!expected.includes(-1));
  const frames=history.map((h,i)=>{
    const before=i===0||!history[i-1].removeNext;
    const v=h.result==="returned"?"(.returned "+i+" "+!!h.peerDead+")":"."+h.result;
    return "⟨"+[before,v,life(h.stop),!h.removeSelf].join(",")+"⟩";
  });
  const term="observeWeb (authorize "+L(policy??"required")+" "+trusted+" "+life(initial)+" ["+frames.join(",")+"] (fun _ => "+dieAtHost+"))";
  test.observe("("+term+" == ["+expected.join(",")+"])",true);
}
for(const h of histories) for(const p of [undefined,"required","anonymous","deny"])
  for(const trusted of [false,true]) for(const dead of [false,true]) scenario(h,p,trusted,"",dead);
for(const off of ["disposed","ownerGone","aborted","destroyed"]) scenario([ok],"required",true,off,false);

const browser={id:"same"}, operator={id:"same"}, peers=new Map([["registered",operator]]);
for(const browserOK of [true,false]) for(const id of [undefined,"registered","absent"]) for(const tls of [true,false]) {
  let apiCalls=0;
  const verifier=tokenLookup({get:()=>({protocol:tls?"https:":"http:"})},{
    isAuthenticated:(_r,secure)=>{assert.equal(secure,tls);return browserOK;},
    authenticateApi:(_r,secure)=>{apiCalls++;assert.equal(secure,tls);return id;},
  },browser,peers);
  const selected=verifier.authenticate({});
  const term="tokenPeer "+browserOK+" 0 "+(id===undefined?"none":"(some "+L(id)+")")+' (fun k => if k = "registered" then some 1 else none)';
  const expected=selected===browser?"some 0":selected===operator?"some 1":"none";
  test.observe("("+term+" == "+expected+")",true);
  assert.equal(apiCalls,browserOK?0:1);
}
// Use the normal index and connect exchanges in two independent in-memory
// test installations. Fixture cookies and keys stay in this process.
const crypto=require("node:crypto");
const cookieTree=file("host/authentication-token/src/browser-auth.ts");
let tick=1000;
class FixtureDate extends Date {static now(){return tick;}}
const names=["DAY_MILLISECONDS","SECRET_BYTES","TOKEN_QUERY","COOKIE_PREFIX","COOKIE_PAYLOAD_VERSION",
  "BASE64URL_PATTERN","PROCESS_LAUNCH_TOKENS","isRecord","encodeBase64Url","decodeBase64Url","processLaunchToken",
  "header","requestAudience","tokenMatches","cookieName","cookieValue","sessionCookie","signature","encodeCookie","decodeCookie"];
const Auth=load(declarations(cookieTree,names)+"\n"+classNamed(cookieTree,"BrowserAuth").getText(),"BrowserAuth",{
  createHash:crypto.createHash,createHmac:crypto.createHmac,timingSafeEqual:crypto.timingSafeEqual,randomBytes:crypto.randomBytes,
  Date:FixtureDate,CONNECT_PATH:"/connect",
});
const apps=[new Auth({},crypto.randomBytes(32),30),new Auth({},crypto.randomBytes(32),30)];
const maxAge=30*86400000;
async function cookieCases(){
for(const kind of ["browser","api"]){
  tick=1000;
  const host="fixture.invalid",url=apps[0].authenticatedUrl("http://"+host+(kind==="api"?"/connect":"/"));
  const req={method:"GET",url,headers:{host}};
  let cookie;
  const res={writeHead:(status,headers)=>{
    assert.equal(status,kind==="api"?302:303);
    cookie=headers["set-cookie"].split(";")[0];
  },end(){}};
  if(kind==="browser")apps[0].authorizeIndex(req,res,false);
  else apps[0].authorizeConnect(req,res,false,()=>"operator-A");
  for(const requestTime of [999,1000,1001,1000+maxAge-1,1000+maxAge,1000+maxAge+1])
  for(const sameHost of [true,false]) for(const sameKey of [true,false]) for(const registered of [true,false]){
    tick=requestTime;
    const browserPeer={signal:{aborted:false}}, apiPeer={signal:{aborted:false}};
    const ctx={fiber:{uid:0},logger:{warn(){}},effect:f=>f()};
    const reg=new Registry(ctx);
    const auth=apps[sameKey?0:1],operators=new Map(registered?[["operator-A",apiPeer]]:[]);
    reg.register(tokenLookup({get:()=>({protocol:"http:"})},auth,browserPeer,operators));
    const hook=install.call({isTrustedRequest:()=>true,authentication:reg});
    const web=new Web();
    web.ctx={bail:(_self,_channel,r,policy)=>hook(r,policy)};
    const audience=sameHost?host:"other.invalid";
    const result=web.authorize({url:new URL("http://"+audience+"/"),headers:{host:audience,cookie}},undefined);
    const expected=result.kind==="deny"?[2,result.status]:[1,result.peer===browserPeer?0:1];
    if(result.kind==="allow")assert.ok(result.peer===browserPeer||result.peer===apiPeer);
    const claims="⟨"+(kind==="api"?'(.api "operator-A")':".browser")+","+L(host)+",1000,"+(1000+maxAge)+"⟩";
    const read="(⟨some "+L(audience)+",some "+claims+","+sameHost+",32,32,"+sameKey+","+tick+","+maxAge+"⟩ : CookieRead)";
    const ops='(fun k => if '+registered+' && k == "operator-A" then some 1 else none)';
    const frame="tokenFrame (cookiesSelect "+read+" "+read+" 0 "+ops+") true true {} (fun _ => false)";
    test.observe('(observeWeb (authorize "required" true {} ['+frame+'] (fun _ => false)) == ['+expected.join(",")+"])",true);
    const httpRequest={method:"GET",url:"/fixture",socket:{destroyed:false},headers:{host:audience,cookie}};
    const res=new (require("node:events").EventEmitter)();
    res.writeHead=()=>{};res.end=()=>{res.writableEnded=true;};
    let delivered=[0];
    const endpoint={authorize:web.authorize.bind(web),responderFor:()=>({handler:(_req,_res,got)=>{
      assert.ok(got===browserPeer||got===apiPeer);
      delivered=[2,got===browserPeer?0:1];
    }})};
    await handler.call(endpoint)(httpRequest,res);
    test.observe('(observeDelivery (delivery true false false (authorize "required" true {} ['+frame+'] (fun _ => false))) == ['+delivered.join(",")+"])",true);
  }
}
}
const webTree=file("host/webserver/src/index.ts");
const handle=only(webTree,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="handle"&&n.initializer?.getText().includes("this.responderFor"));
const handler=load("function bind(){return "+handle.initializer.getText()+"}","bind");
async function checkDelivery(){
  const {EventEmitter}=require("node:events");
  const p={id:"same",signal:{aborted:false}},q={id:"same",signal:{aborted:false}};
  for(const route of ["none","resource","handler"]) for(const admitted of [p,q,undefined,403])
  for(const aborted of [false,true]) for(const destroyed of [false,true]){
    const res=new EventEmitter();res.writeHead=()=>{};res.end=()=>{res.writableEnded=true;};
    const req={url:"/fixture",method:"GET",headers:{},socket:{destroyed:false}};
    let observation=[0];
    function receive(value){observation=value===undefined?[1]:[2,[p,q].indexOf(value)];assert.ok(!observation.includes(-1));}
    const server={
      responderFor:()=>route==="none"?undefined:route==="resource"?{resource:{},auth:"required"}:
        {handler:(_req,_res,got)=>receive(got),auth:"required"},
      authorize:()=>{if(aborted)res.emit("close");req.socket.destroyed=destroyed;
        return admitted===403?{kind:"deny",status:403}:{kind:"allow",peer:admitted};},
      serveResource:(_req,_res,_target,_resource,_signal,got)=>receive(got),
    };
    await handler.call(server)(req,res);
    const answer=admitted===403?"(.deny 403)":admitted===undefined?"(.allow none)":"(.allow (some "+[p,q].indexOf(admitted)+"))";
    const term="observeDelivery (delivery "+(route!=="none")+" "+aborted+" "+destroyed+" "+answer+")";
    test.observe("("+term+" == ["+observation.join(",")+"])",true);
  }
}
cookieCases().then(checkDelivery).then(()=>console.log("Recorded "+test.write()+" host and verifier-registry decisions."))
  .catch(e=>{console.error(e);process.exitCode=1;});
