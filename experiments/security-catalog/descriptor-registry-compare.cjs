// Drive the stock registration effect, disposer, descriptor lookup and ordinary
// prepareInvocation. The fixture supplies package approval and a reflected
// descriptor; stop observation at entry to resolveReceiverContext.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {literal:L,oracle}=require("./oracle.cjs");
const src=file("typert/registry/src/service.ts"), gw=file("api/gateway/src/index.ts");
const classes=names=>names.map(name=>src.statements.find(n=>n.name?.text===name).getText()).join("\n");
const Store=load(declarations(src,["typertEndpoint","validateInvocation","validateCodec","validateWireName","validateSegment","validateNonempty"])+
  classes(["ChangeSource","DescriptorStore"]),"DescriptorStore");
const register=src.statements.find(n=>n.name?.text==="TypertRegistry").members.find(m=>m.name?.text==="register");
const Registry=load("class Actual {"+register.getText()+"}","Actual");
const helpers=load(declarations(gw,["assertPeerLive","isPlainObject","isObject","assertJsonValue","assertExactArguments","decode","validateArguments","endpointOf"]),
  "{assertPeerLive,assertExactArguments,validateArguments,endpointOf}",{TypertGatewayError:Error});
const Gateway=methods(gw,["resolveDescriptor","prepareInvocation"],{...helpers,TypertGatewayError:Error});
const defs=["open DescriptorRegistry Lean",
  'private def view (ep tag : String) : HttpRouting.Descriptor := ⟨ep,none,[⟨tag,"json","src-json",false,fun v => some (some v)⟩]⟩',
  'private def reflected (_ : String) := some "reflected"',
  'private def tables : HttpRouting.Tables := ⟨fun _ _ => none,false,fun _ => false,fun _ => false,fun _ => false,fun _ => "owner",fun _ => true⟩',
  'private def reaches (s : State String) (ep field : String) := let x : HttpRouting.Access := ⟨fun _ => true,fun k => (resolve s reflected k).map (view k),fun _ _ => [],fun _ _ => false,fun _ _ _ _ => none⟩; HttpRouting.lookupReached (some (.ordinary 0 ep (Json.mkObj [(field,toJson true)]))) tables x'
];
const check=oracle(out,"DescriptorRegistryObservations","DescriptorRegistry",defs);
const store=new Store("local",(_change,error)=>{throw error;});
const r=Object.assign(new Registry(),{schemas:new Map(),packages:new Map(),localStore:store,
  ctx:{effect(generator){return generator().next().value;}},validatePackage(c){return {key:c.package};},validateSchemas(){return [];}});
const actions=[],callbacks=new Map(), groups=new Map();
const codec={mode:"src-json"};
function desc(ep,id,tag,schemaOK=true) {
  const [namespace,method]=ep.split("/");
  return {namespace,method,id,service:schemaOK?"fixture":"#",invocation:{kind:"direct"},parameters:[{name:tag,wire:tag,source:"json",codec}],
    result:codec,tag,schemaOK};
}
const g=Object.assign(new Gateway(),{ctx:{typert:{local:store}},resolveSrcDescriptor:(ns,m,k)=>desc(k,k,"reflected")});
const a=desc("catalog/read","i","first"),b=desc("catalog/list","j","second"),c=desc("catalog/read","k","replacement");
const alternative=desc("catalog/info","other","newfield");
const word=d=>"⟨"+[L(d.namespace+"/"+d.method),L(d.id),L(d.tag),d.schemaOK].join(",")+"⟩";
async function inspect() {
  const name="s"+actions.length;
  defs.push("private def "+name+" : State String := (["+actions.join(",")+"] : List (Action String)).foldl step {}");
  for (const ep of ["catalog/read","catalog/list","catalog/info"]) {
    const [ns,m]=ep.split("/");
    let target;
    try {target=g.resolveDescriptor(ns,m,ep);} catch(error){assert.equal(error.message,"gateway/definition-unavailable");}
    if(store.get(ep))assert.equal(target,store.get(ep));
    check.observe(name+".seen "+L(ep),store.hasSeen(ep));
    check.observe("(resolve "+name+" reflected "+L(ep)+').getD "withdrawn"',target?.tag??"withdrawn");
    for(const field of ["first","replacement","reflected"]) {
      let reached=false;
      g.resolveReceiverContext=async()=>{reached=true;throw Error("observed lookup");};
      try {await g.prepareInvocation({namespace:ns,method:m,args:{[field]:true},peer:{principal:{kind:"owner"},signal:{aborted:false}}},new AbortController());}
      catch(error){assert.ok(["observed lookup","gateway/definition-unavailable","gateway/arguments-invalid"].includes(error.message),error);}
      check.observe("reaches "+name+" "+L(ep)+" "+L(field),reached);
    }
  }
}
async function install(owner,ds,accept) {
  const terms="["+ds.map(word).join(",")+"]";
  check.observe("valid s"+actions.length+" [] [] "+terms,accept);
  const fn=()=>r.register({package:"pkg"+owner,invocations:ds});
  if(accept){callbacks.set(owner,fn());groups.set(owner,ds);}else assert.throws(fn);
  actions.push(".register "+owner+" "+terms);
  await inspect();
}
async function dispose(owner){
  callbacks.get(owner)();
  actions.push(".withdraw "+owner+" ["+groups.get(owner).map(word).join(",")+"]");
  await inspect();
}
(async()=>{
  await inspect();
  await install(1,[a,b],true);
  await install(2,[alternative,c],false);
  await install(3,[alternative,desc("catalog/extra","j","conflict")],false);
  await install(4,[alternative,desc("catalog/extra","z","bad",false)],false);
  await dispose(1);
  await install(5,[alternative,desc("catalog/info","fresh","sameEndpoint")],false);
  await install(6,[alternative,desc("catalog/extra","other","sameId")],false);
  await install(7,[c],true);
  await dispose(1);
  await install(8,[b,alternative],true);
  await dispose(7); await dispose(8);
  console.log("Recorded "+check.write()+" descriptor registry and receiver-lookup observations.");
})().catch(error=>{console.error(error);process.exitCode=1;});
