// All environment objects are private fixtures. The pinned CLI runs its two-file
// loader with Node's real parseEnv. The provider and snapshot methods run unchanged.
const assert = require("node:assert/strict");
const path = require("node:path").posix;
const {parseEnv} = require("node:util");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
const {oracle}=require("./oracle.cjs");
require("./extract-launch-credentials.cjs")(compiler,root,out);
const env=file("util/launch-environment/src/index.ts"),boot=file("boot/app-boot/src/index.ts"),local=file("credentials/credentials-local/src/index.ts");
const read=(src,names,values={})=>load(declarations(src,names),"({"+names.join(",")+"})",values);
const names=["BOOTSTRAP_NAMES","BOOTSTRAP_PREFIXES","HOME_LAYER_PROXY_NAMES","HOME_LAYER_ENDPOINT_NAMES","isBootstrapOnly","isHomeLayerRouteName"];
const constants=read(boot,names);
const q=JSON.stringify, bool=Boolean, list=(xs,f)=>"["+xs.map(f).join(",")+"]";
const units=s=>list(Array.from(s),c=>c.codePointAt(0));
const rows=obj=>list(Object.entries(obj),([k,v])=>"("+q(k)+","+units(v)+")");
const opt=(v,f)=>v===undefined?"none":"(some "+f(v)+")";
const layer=l=>"⟨"+q(l.source)+","+opt(l.path,q)+","+rows(l.values)+"⟩";
const entry=e=>"⟨"+q(e.source)+","+opt(e.path,q)+","+units(e.value)+"⟩";
const resolved=e=>"("+q(e.source)+","+units(e.value)+")";
const info=e=>"⟨"+e.configured+","+opt(e.source,q)+","+e.writable+","+opt(e.masked,units)+"⟩";
const aliases=new Set();
function remember(names){for(const n of names)aliases.add(n);}
const defs=["open LaunchCredentials Credentials"];
const checks=oracle(out,"LaunchCredentialObservations","LaunchCredentials",defs);
const stages=[];
function instance(windows,initial={}){
  const normalize=k=>windows?k.toUpperCase():k;
  // Model the platform's case-insensitive process.env *in this fixture*.
  const values={...initial};
  const key=k=>Object.keys(values).find(n=>normalize(n)===normalize(k))??k;
  const ambient=new Proxy(values,{get:(t,k)=>typeof k==="string"?t[key(k)]:t[k],
    set:(t,k,v)=>{t[key(k)]=v;return true;}});
  const process={env:ambient,platform:windows?"win32":"darwin"};
  const impl=read(env,["SOURCE_ORDER","DSH_LAUNCH_ENVIRONMENT_KEY","lookupKey","createLaunchEnvironmentSnapshot","launchEnvironmentOf"],{process});
  const Provider=methods(local,["inherited","dotenvFallback","resolve","describe"],{
    launchEnvironmentOf:impl.launchEnvironmentOf,...read(local,["maskCredential"])
  });
  return {impl,values,process,Provider,norm:windows?"upperName":"id"};
}
const authTree=file("account/deepseek-auth/src/index.ts"),searchTree=file("web/web-search-deepseek/src/index.ts");
const defaults=read(file("web/web-search-deepseek/src/provider.ts"),["DEEPSEEK_DEFAULT_BASE_URL"]);
function consumers(impl){
  const route=read(searchTree,["name","SEARCH_BASE_URL_ENV","resolveOptions"],{launchEnvironmentOf:impl.launchEnvironmentOf,
    credentialRef:k=>k,...defaults});
  const Auth=methods(authTree,["unconnected"],{...read(authTree,["DEEPSEEK_BASE_URL_ENV","OFFICIAL_BASE_URL"]),
    DeploymentError:Error,launchEnvironmentOf:impl.launchEnvironmentOf});
  return {route,Auth};
}
async function lookupCases(){
  for(const windows of [false,true]){
    const {impl,Provider,norm}=instance(windows,{REF:"ambient"});
    const sourceTags=["user-env","process","project-env"];
    for(let mask=0;mask<27;mask++){
      const values=["","one","absent"];
      const layers=sourceTags.map((source,i)=>{
        const slot=values[Math.floor(mask/(3**i))%3];
        const key=windows && i===2?"ref":"REF";
        return {source,...(i===1?{}:{path:"/"+source}),values:slot==="absent"?{}:{[key]:slot=== ""?"":source+"-value"}};
      });
      const snapshot=impl.createLaunchEnvironmentSnapshot(layers);
      const saved=list(layers,layer);
      for(const l of layers)l.values.REF="changed-after-copy";
      const stored=mask%4===0?{"REF":"provider-1234567890123456"}:{};
      const host=new Provider();Object.assign(host,{ctx:{get:k=>k===impl.DSH_LAUNCH_ENVIRONMENT_KEY?snapshot:undefined},values:new Map(Object.entries(stored))});
      const result=await host.resolve("REF"),view=await host.describe("REF");
      const selected=snapshot.getFrom("REF",["user-env","project-env"]);
      const t="let l : List Layer := "+saved+"; let e := inputs "+norm+" l "+rows(stored)+' "REF"; ';
      stages.push(t+"decide (resolve e = "+opt(result,resolved)+" ∧ Credentials.describe e = "+info(view)+
        ' ∧ getFrom '+norm+' l "REF" ["user-env","project-env"] = '+opt(selected,entry)+")");
    }
    const versions=[{source:"process",values:{REF:"earlier"}},{source:"user-env",path:"/home",values:{REF:"home"}},
      {source:"process",values:{ref:"lower",REF:"last",MixedKey:"",Other:"other"}}];
    const s=impl.createLaunchEnvironmentSnapshot(versions);
    const host=new Provider();host.ctx={get:()=>undefined};host.values=new Map();
    const bare=await host.resolve("REF");
    stages.push('decide (resolve (inputs '+norm+' [⟨"process",none,'+rows({REF:"ambient"})+'⟩] [] "REF") = '+opt(bare,resolved)+')');
    for(const name of ["REF","ref","MixedKey","Other","Missing"]){
      remember([name]);
      for(const which of [[],["project-env","user-env"],sourceTags,["user-env","user-env","process"]]){
        stages.push('decide (getFrom '+norm+' '+list(versions,layer)+' '+q(name)+' '+list(which,q)+' = '+opt(s.getFrom(name,which),entry)+')');
      }
    }
  }
}
async function launchCase({win=false,same=false,project,user,inherited={},managed={},keys=["REF"]}){
  const {values,process,impl,Provider,norm}=instance(win,inherited);
  const cwd=same?"/home":"/project",home="/home";
  const files={["/project/.env"]:project,["/home/.env"]:same?project:user};
  const attempted=[];
  const cli=read(boot,[...names,"readEnvLayer","loadLayeredEnv"],{
    resolve:path.resolve,resolveDshHome:()=>home,process,parseEnv,createLaunchEnvironmentSnapshot:impl.createLaunchEnvironmentSnapshot,
    readFileSync:(p)=>{attempted.push(p);const v=files[p];if(v===undefined||v instanceof Error)throw (v??Object.assign(new Error("absent"),{code:"ENOENT"}));return v;}
  });
  let snapshot;
  const calls=[];
  try{snapshot=cli.loadLayeredEnv("dsh",cwd,line=>calls.push(line));}catch(e){assert.match(e.message,/only the launching environment may set/);}
  const parse=(data)=>typeof data==="string"?parseEnv(data):undefined;
  const p=parse(project),u=parse(user);
  const leanFile=(dir,obj)=>opt(obj,vals=>"⟨"+q(dir+"/.env")+","+rows(vals)+"⟩");
  const all=[...new Set([...keys,...Object.keys(inherited),...Object.keys(p??{}),...Object.keys(u??{})])];
  remember(all);
  const query="let b := boot upperName "+norm+" "+same+" "+rows(inherited)+" "+leanFile(cwd,p)+" "+leanFile(home,u)+"; ";
  const fields=all.map(k=>"valueAt "+norm+" b.ambient "+q(k)+" = "+opt(process.env[k],units));
  if(snapshot)fields.push(...all.map(k=>'(b.snapshot.bind fun l => getFrom '+norm+' l '+q(k)+' LaunchCredentialData.order) = '+opt(snapshot.get(k),entry)));
  fields.push("b.snapshot.isSome = "+bool(snapshot));
  if(snapshot){
    const ref=keys.includes("DEEPSEEK_API_KEY")?"DEEPSEEK_API_KEY":"REF";
    const host=new Provider();
    host.ctx={get:k=>k===impl.DSH_LAUNCH_ENVIRONMENT_KEY?snapshot:undefined};host.values=new Map(Object.entries(managed));
    const actual=await host.resolve(ref),view=await host.describe(ref);
    const query="inputs "+norm+" l "+rows(managed)+" "+q(ref);
    fields.push("(b.snapshot.bind fun l => resolve ("+query+")) = "+opt(actual,resolved),
      "(b.snapshot.map fun l => Credentials.describe ("+query+")) = some ("+info(view)+")");
  }
  if(snapshot && keys.includes("DEEPSEEK_BASE_URL")){
    const ctx={get:k=>k===impl.DSH_LAUNCH_ENVIRONMENT_KEY?snapshot:undefined,deepseekAuth:{routeKind:()=>"api-key"}};
    const {Auth,route}=consumers(impl);
    const auth=new Auth();auth.ctx=ctx;
    const base=snapshot.get("DEEPSEEK_BASE_URL")?.value;
    const valid=v=>{try{const u=new URL(v);return ["http:","https:"].includes(u.protocol)&&!u.username&&!u.password;}catch{return false;}};
    const urlOk = base!==undefined&&valid(base)?"(fun v => v == "+units(base)+")":"(fun _ => false)";
    for(const kind of ["account","api-key"]){
      let answer;
      try{answer=auth.unconnected(kind).baseURL;}catch(e){assert.ok(e instanceof Error);}
      fields.push("(b.snapshot.bind fun l => unconnectedBase "+norm+" l "+(kind==="api-key")+" "+urlOk+") = "+opt(answer,units));
    }
    for(const cfg of [undefined,"","https://configured.invalid/v1"]){
      const o=route.resolveOptions(ctx,{apiKeyEnv:"REF",baseURL:cfg});
      assert.equal(o.authRequest(undefined,"https://fixture.invalid").connections["api-key"].baseURL,o.baseURL);
      fields.push("(b.snapshot.map fun l => searchBase "+norm+" l "+opt(cfg,units)+") = some "+units(o.baseURL));
    }
  }
  if(!snapshot)assert.deepEqual(values,inherited);
  if(same)assert.deepEqual(attempted,["/home/.env"]);
  stages.push(query+"decide ("+fields.join(" ∧ ")+")");
}
async function main(){
  remember(["REF","ref"]);
  await lookupCases();
  const protectedKeys=[...constants.BOOTSTRAP_NAMES,...constants.BOOTSTRAP_PREFIXES.map(s=>s+"FIXTURE")];
  for(const name of protectedKeys){
    const project="REF=ordinary\n"+name+"=opaque";
    await launchCase({project,user:"REF=home"});
    await launchCase({project:"REF=ordinary",user:name+"=opaque"});
  }
  for(const name of [...constants.HOME_LAYER_PROXY_NAMES,...constants.HOME_LAYER_ENDPOINT_NAMES]){
    for(const k of [name,name.toLowerCase()]){
      await launchCase({same:true,project:k+"=route",keys:[name,k]});
      await launchCase({win:true,project:"REF=project",user:k+"=route",keys:[name,k]});
    }
  }
  for(const win of [false,true]){
    await launchCase({win,inherited:{REF:""},project:"REF=project\nEXTRA=yes",user:"REF=home"});
    await launchCase({win,project:"ref=first\nREF=second",user:"OnlyHome=y\nREF=z"});
    await launchCase({win,project:"REF=\nQUOTED='a b'",user:"REF=home"});
    await launchCase({win,project:new Error("unreadable"),user:"REF=home"});
    await launchCase({win,project:"REF=project",user:"PATH=invalid",inherited:{OTHER:"original"}});
  }
  const endpoints=["DEEPSEEK_BASE_URL","DEEPSEEK_SEARCH_BASE_URL"];
  for(const win of [false,true]){
    for(const base of ["","relative","https://service.invalid/v1","http://local.invalid/"]){
      const user="DEEPSEEK_BASE_URL="+base+"\nDEEPSEEK_SEARCH_BASE_URL="+base;
      await launchCase({win,project:"REF=project",user,keys:endpoints});
      await launchCase({win,project:"REF=other",user,inherited:{DEEPSEEK_BASE_URL:"https://inherited.invalid"},keys:endpoints});
      await launchCase({win,same:true,project:user,keys:endpoints});
    }
  }
  for(const managed of [{},{DEEPSEEK_API_KEY:"nominal-managed"}]){
    for(const inherited of [{},{DEEPSEEK_API_KEY:""},{DEEPSEEK_API_KEY:"nominal-process"}]){
      await launchCase({project:"DEEPSEEK_API_KEY=nominal-project",user:"DEEPSEEK_API_KEY=nominal-user",
        inherited,managed,keys:["DEEPSEEK_API_KEY",...endpoints]});
    }
  }
  // Capture JS uppercasing for each fixture name independently of lookup.
  // The universal theorem takes this host primitive as an argument.
  defs.push("private def upperName (name : String) : String := ("+list([...aliases].filter(n=>n!==n.toUpperCase()),n=>"("+q(n)+","+q(n.toUpperCase())+")")+
    " : List (String × String)).lookup name |>.getD name");
  for(const check of stages)checks.observe(check,true);
  console.log("Launch policy, snapshot provenance and credential resolution observations:",checks.write());
}
main().catch(e=>{console.error(e);process.exitCode=1;});
