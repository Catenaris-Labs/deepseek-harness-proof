const assert = require("node:assert/strict");
const fs = require("node:fs"), path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, methods, declarations, load} = require("./source-fixture.cjs")(compiler, root);
const runtime = require("./gateway-runtime-fixture.cjs")(compiler, root);
const {Gateway, Remote, RemoteError, z, ui, utils} = runtime;
require("./extract-credential-rpc.cjs")(compiler,root,out,z);

const read = (tree,names,bindings={}) =>
  load(declarations(tree,names),"({"+names.join(",")+"})",bindings);
const api = file("api/settings-controller/src/credentials.ts");
const brand = read(file("credentials/credentials/src/index.ts"),["REF_PATTERN","isCredentialRefName","credentialRef"],{brandString:v=>v});
const bindings = {...brand,Remote,RemoteError,...read(api,
  ["MAX_DESCRIBE_REFS","credentialRefSchema","setRequestSchema","unsetRequestSchema","describeRequestSchema","parseRequest","projectCredentialInfo"],{z,RemoteError})};
const source = api.statements.find(n=>ts.isClassDeclaration(n)&&n.name.text==="CredentialsController");
const body = source.members.filter(ts.isMethodDeclaration).map(n=>n.getText()).join("\n");
const js = ts.transpileModule("class Controller {"+body+"}",{compilerOptions:{target:ts.ScriptTarget.ES2022,
  experimentalDecorators:false}}).outputText;
const Controller = Function(...Object.keys(bindings),js+"\nreturn Controller")(...Object.values(bindings));
const controller = new Controller(), g = new Gateway();
controller.typertRemote = {service:controller,serviceKey:"credentialsController",namespace:"credentials"};
const service = k => {assert.equal(k,"credentialsController");return controller;};
g.ctx = {reflect:{props:{credentialsController:{type:"service"}}},get:service,extend:()=>({get:service}),
  typert:{local:{get:()=>undefined,hasSeen:()=>false},lookups:{definitions:()=>[]}}};
g.resolveParameter = methods(file("api/gateway/src/index.ts"),["resolveParameter"],runtime.gatewayFns).prototype.resolveParameter;
const schema = file("client/connection/src/rpc-schema.ts");
const clientRequestSchema = read(schema,["rpcIdSchema","clientRequestSchema"],{z}).clientRequestSchema;
const host = read(file("client/connection/src/rpc-host.ts"),["ENDPOINT_SEGMENT_PATTERN","endpointFromPath",
  "rpcFetchHandler","invalidEnvelopeResponse","errorResponse","fullResponse"],
  {clientRequestSchema,INVALID_REQUEST_RPC_ID:"invalid-request",brandString:v=>v});
const handler = host.rpcFetchHandler("/api",g.dispatchRpc.bind(g));
const peer = require("./event-source-fixture.cjs")(compiler,root).peer("owner");
const id = 'key-"reply"';
const client = read(file("client/connection/src/client/rpc.ts"),["CHANNEL_PATTERN","ENDPOINT_SEGMENT_PATTERN",
  "isRecord","parseConnectionResponse","assertTarget","createWebConnectionRpc"],{randomUuid:()=>id,brandString:v=>v});
let bytes;
const rpc = client.createWebConnectionRpc(async (route,init)=>{
  const response = await handler.fetch(new Request("http://localhost/"+route,init),peer);
  assert.equal(response.status,200);bytes=await response.clone().text();return response;
});
const Browser = methods(ui,["invoke","prepareInvocation"],utils);
const browser = Object.assign(new Browser(),{ownerCtx:{get:()=>({rpc})}});
const mount = {active:true,abort:new AbortController()};
function invoke(m,...args){
  return browser.invoke(g.resolveDescriptor("credentials",m,"credentials/"+m),undefined,mount,{},args);
}
const makeOps = read(file("client/ui-settings-models/src/client/operations.ts"),["createModelsOperations"]).createModelsOperations;
const model = makeOps({remote:{credentials:{set:(...a)=>invoke("set",...a),unset:r=>invoke("unset",r)}}});
const Card = methods(file("client/ui-settings-web-search/src/client/web-search-card-controller.ts"),
  ["writeKey","readCredential","resetCredentialReference"],{});
const Form = methods(file("client/ui-primitives/src/settings-form/form-model.ts"),["save","plan"],{});
const q = JSON.stringify, opt = (v,fn)=>v===undefined?"none":"(some "+fn(v)+")";
const observations = ["import CredentialRpc","open HarnessSecurity.CredentialRpc"];
function check(term,expected){observations.push("#guard ("+term+") == "+expected);}
async function controllerCase(ref,value,method,mounted,failure){
  let calls=0;
  const store = async(...args)=>{
    calls++;assert.deepEqual(args,method==="set"?[ref,value]:[ref]);
    if(failure==="throw")throw "busy";
    if(failure==="error")throw Object.assign(Error("busy"),{privateContext:value});
  };
  controller.ctx={get:()=>mounted?{set:store,unset:store}:undefined};
  const message = method==="set"?await model.storeCredential(ref,value):await model.removeCredential(ref);
  const change = method==="set"?"(.set "+q(value)+")":".unset";
  const r = "(reason "+q(ref)+" "+change+" "+mounted+" "+opt(failure&&"busy",q)+")";
  check("(wire "+q(id)+" "+r+").text",q(bytes));
  check("modelsMessage "+r,opt(message,q));
  assert.equal(calls,Number(mounted&&brand.isCredentialRefName(ref)&&(method==="unset"||value!=="")));
}
// Start at one submitted secret-only draft. Selection and disposal may change
// while describe is pending. Publishing the resulting badge is observed locally.
async function cardCase(settled,view,mode){
  let current="SELECTED", reads=0, writes=0;
  const card=Object.assign(new Card(),{savingRef:"WRITTEN",credential:{ref:current,configured:false,writable:true},
    credentialReadSequence:0,disposed:mode==="before",ref:()=>current,publish(){}});
  card.ctx={remote:{credentials:{
    set:async(ref,value)=>{writes++;assert.deepEqual([ref,value],["WRITTEN","new"]);if(settled===undefined)throw Error("offline");return {ok:settled};},
    describe:async names=>{reads++;assert.deepEqual(names,["SELECTED","WRITTEN"]);
      if(mode==="stale")card.credentialReadSequence++;
      if(mode==="changed")current="NEXT";
      if(mode==="disposed")card.disposed=true;
      return mode==="read-refused"?{ok:false}:{ok:true,value:{SELECTED:{configured:true,writable:true},
        ...(view===undefined?{}:{WRITTEN:{configured:view,writable:true}})}};
    }}}};
  const form=Object.assign(new Form(),{scope:{getSnapshot:()=>({writable:true})},publish(){},
    staged:new Map([["key",{text:"  new  "}]]),secretSpecs:new Map([["key",{write:v=>card.writeKey(v)}]])});
  await form.save();
  const r="(⟨"+[mode!=="before",mode==="disposed",mode!=="read-refused",1,mode==="stale"?2:1,mode!=="changed"].join(",")+"⟩ : Read)";
  const term="clearsDraft "+opt(settled,String)+" "+r+" "+opt(view,String);
  check(term,String(form.staged.size===0));check("!("+term+")",String(form.failed));
  if(settled!==undefined)check("canInstall "+r,String(card.credential.configured));
  assert.equal(writes,1);assert.equal(reads,Number(settled!==undefined&&mode!=="before"));
}
// Carry both requests through the reflected gateway and return the pinned
// provider's describe view. Only the local file-write outcome is supplied.
const localSource=file("credentials/credentials-local/src/index.ts");
const launch=read(file("util/launch-environment/src/index.ts"),
  ["DSH_LAUNCH_ENVIRONMENT_KEY","SOURCE_ORDER","lookupKey","createLaunchEnvironmentSnapshot","launchEnvironmentOf"]);
const Local=methods(localSource,["set","describe","inherited","dotenvFallback"],
  {...launch,...read(localSource,["maskCredential"])});
async function stockCase(layer,refused){
  const ref="SEARCH_KEY";
  const environment=launch.createLaunchEnvironmentSnapshot(
    ["process","project-env","user-env"].map(source=>({source,values:layer===source?{[ref]:"old"}:{}})));
  const local=Object.assign(new Local(),{ctx:{get:()=>environment},
    values:new Map(layer==="file"?[[ref,"old"]]:[])});
  local.write=async(k,v)=>{if(refused)throw Error("fixed reason"); local.values.set(k,v);};
  controller.ctx={get:()=>local};
  const replies=[];
  const card=Object.assign(new Card(),{ctx:{remote:{credentials:{
    set:async(...a)=>{const result=await invoke("set",...a);replies.push(result.ok);return result;},
    describe:async names=>{const result=await invoke("describe",names);assert.equal(result.ok,true);return result;}
  }}},ref:()=>ref,savingRef:ref,credentialReadSequence:0,disposed:false,
    credential:{ref,configured:false,writable:true},publish(){}});
  const form=Object.assign(new Form(),{scope:{getSnapshot:()=>({writable:true})},publish(){},
    staged:new Map([["key",{text:"new"}]]),secretSpecs:new Map([["key",{write:v=>card.writeKey(v)}]])});
  await form.save();
  assert.deepEqual(replies,[!refused]);
  const stored=!refused?"(some [110,101,119])":layer==="file"?"(some [111,108,100])":"none";
  const inherited=layer==="process"?"(some [111,108,100])":"none";
  const fallback=layer.endsWith("-env")?"(some ("+q(layer)+",[111,108,100]))":"none";
  const entry="(⟨"+[stored,inherited,fallback].join(",")+"⟩ : HarnessSecurity.Credentials.StoreEntry)";
  const term="clearsDraft (some "+!refused+") ⟨true,false,true,1,1,true⟩ "+
    "(some (HarnessSecurity.Credentials.describe "+entry+").configured)";
  check(term,String(form.staged.size===0));check("!("+term+")",String(form.failed));
  assert.equal(local.values.get(ref),!refused?"new":layer==="file"?"old":undefined);
}
async function main(){
  for(const ref of ["A","_0","9A","é","BAD-NAME",""])for(const method of ["set","unset"]){
    for(const value of method==="set"?[""," ","first","other"]:[""]){
      for(const [mounted,fault] of [[true,undefined],[true,"throw"],[true,"error"],[false,undefined]])
        await controllerCase(ref,value,method,mounted,fault);
    }
  }
  for(const result of [true,false,undefined])for(const view of [true,false,undefined])
    for(const mode of ["live","before","disposed","stale","changed","read-refused"])await cardCase(result,view,mode);
  for(const layer of ["absent","file","process","project-env","user-env"])
    for(const refused of [false,true])await stockCase(layer,refused);
  await require("./credential-ref-file-compare.cjs")({root,out,file,methods,read,controller,model,id,invoke,reply:()=>bytes});
  fs.writeFileSync(path.join(out,"CredentialRpcObservations.lean"),observations.join("\n")+"\n");
  console.log("Credential RPC and key-only settings form:",observations.length-2,"source observations");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
