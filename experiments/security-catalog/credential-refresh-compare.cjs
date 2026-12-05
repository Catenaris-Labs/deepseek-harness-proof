// Run the pinned watcher, parser, permission check and delta enumeration.
// Filesystem syscalls, logger transport and notification receivers are fixtures.
const assert = require("node:assert/strict");
const path = require("node:path");
const {createRequire} = require("node:module");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,root);
const {oracle} = require("./oracle.cjs");
const fixture = require("./record-equality-fixture.cjs");
require("./extract-credential-refresh.cjs")(compiler,root,out);
const local = file("credentials/credentials-local/src/index.ts");
const api = file("credentials/credentials/src/index.ts");
const read = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
const brands = read(api,["REF_PATTERN","KEY_SEGMENT_PATTERN","credentialRef","isCredentialRefName","credentialKey","parseCredentialKey"],{brandString:v=>v});
const req = createRequire(path.join(root,"packages/credentials/credentials-local/package.json"));
const yaml = process.env.DSH_YAML_ROOT || "yaml";
assert.equal(req(path.join(yaml,"package.json")).version,"2.9.0");
const {parseDocument} = req(yaml);
const parse = read(local,["DOCUMENT_VERSION","describeYamlError","parseCredentialsDocument","parseRefs","parseRecords","asSection","parseRecord",
  "assertFields","parseRecordEnv","assertJsonValue","sameJsonValue","isENOENT"],{...brands,parseDocument});
const q = JSON.stringify;
const list = (xs,f) => "["+xs.map(f).join(",")+"]";
const opt = (s,f=q) => s===undefined?"none":"(some "+f(s)+")";
const diagnostic = e => "⟨"+q(e.name)+","+q(e.message)+"⟩";
const issue = e => "⟨"+q(e.code)+","+list(e.linePos??[],p=>"("+p.line+","+p.col+")")+","+q(e.message)+"⟩";
const sys = code => Object.assign(new Error("fixture I/O "+code),{code});
const defs = [...fixture.lean, "open CredentialRefresh StockEvents",
  "private def snapshot (rows : List (String × α)) : Snapshot α := ⟨rows.map Prod.fst, fun k => rows.lookup k⟩",
  "private def store (rs : List (String × String)) (ks : List (String × Tree)) : Records := ⟨snapshot rs,snapshot ks⟩"
];
const checks = oracle(out,"CredentialRefreshObservations","CredentialRefresh",defs);
const filename = "credentials.yaml";
const docs = [];
const empty = {refs:[],records:[]};
function intern(doc) {
  const key = q(doc);
  const i = docs.findIndex(other=>q(other)===key);
  if(i>=0) return i;
  docs.push(doc);return docs.length-1;
}
intern(empty);
const stateOf = host => intern({refs:[...host.values],records:[...host.records]});
const strEntries = entries=>list(entries,([k,v])=>"("+q(k)+","+q(v)+")");
const valid = (v,extras={})=>q({version:1,refs:{REF:v},records:{"app/login":{kind:"grant",payload:{token:v}}},...extras});
const sequences = [
  [{text:valid("nominal-a")},{text:valid("nominal-a")},{text:"version: 1\nrefs: [a,\n"},{text:valid("nominal-b")},
    {text:"version: 1\nrefs:\n  REF: first\n  REF: second\n"},{missing:true},{missing:true},{text:valid("nominal-c")}],
  [{text:valid("nominal-a",{foreign:{example:"value"},"second field":true})},
    {text:valid("nominal-b"),mode:0o100644},{text:valid("nominal-b"),closeLate:true},{text:valid("nominal-b"),closed:true},
    {readError:"EIO"},{statError:"EACCES"},{statError:"ENOENT",canonicalError:true},{missing:true,statError:"ENOENT"}],
  [{text:""},{text:"{}"},{text:"version: 2"},{text:"version: 1\nrefs: {REF: 123}"},{text:"[]"},
    {text:valid("nominal-b"),mode:0o100640,windows:true},{text:"version: 1\nrefs:\n  BROKEN: [a,\n  OTHER: [b,\n"},
    {text:valid("nominal-b"),statError:"ENOENT"},{text:valid("nominal-a"),mode:0o100700}]
];
async function main(){
  const histories=[];
  for(const schedule of sequences){
    let action, calls, warnings, notices, commits;
    const platform={platform:"darwin"};
    const guard=read(local,["GROUP_OTHER_BITS","isENOENT","assertOwnerOnly"],{
      process:platform,stat:async()=>{calls.push("stat");if(action.statError)throw sys(action.statError);return {mode:action.mode??0o100600};},
      canonicalizeWatchPath:async()=>{calls.push("canonical");if(action.canonicalError)throw sys("ENOTDIR");}
    }).assertOwnerOnly;
    const Provider=methods(local,["refresh","reconcileFromDisk","warnIgnoredKeys","changedRefs","changedRecords"],{
      ...parse,...brands,assertOwnerOnly:guard,
      readFile:async()=>{calls.push("read");if(action.readError||action.missing)throw sys(action.readError??"ENOENT");return action.text??"";},
      parseCredentialsDocument:(...args)=>{calls.push("parse");return parse.parseCredentialsDocument(...args);}
    });
    const host=new Provider();
    Object.assign(host,{spec:{filename},values:new Map(),records:new Map(),isClosed:()=>Boolean(action.closeLate),
      ctx:{logger:{warn:(...args)=>warnings.push(args)}},
      notifyUpdated:k=>{notices.push(["reference",k]);commits.push([host.text,stateOf(host)]);},
      notifyRecordUpdated:k=>{notices.push(["record",k]);commits.push([host.text,stateOf(host)]);}
    });
    const trace=[];
    for(action of schedule){
      calls=[];warnings=[];notices=[];commits=[];
      platform.platform=action.windows?"win32":"darwin";host.closed=!!action.closed;
      let parsed="(.ok ⟨0,[]⟩)";
      if(action.text!==undefined){
        try{
          const p=parse.parseCredentialsDocument(action.text,filename);
          parsed="(.ok ⟨"+intern({refs:[...p.refs],records:[...p.records]})+","+list(p.ignoredKeys,k=>q(q(k)))+"⟩)";
        }catch(e){
          const errors=parseDocument(action.text,{prettyErrors:true,uniqueKeys:true}).errors;
          const f=errors.length?"(.syntax "+issue(errors[0])+" "+list(errors.slice(1),issue)+")":"(.other "+diagnostic(e)+")";
          parsed="(.error "+f+")";
        }
      }
      const err=code=>"⟨some "+q(code)+","+diagnostic(sys(code))+"⟩";
      const fs=action.statError?"(.error "+err(action.statError)+")":"(.ok "+(action.mode??0o100600)+")";
      const canonical=action.canonicalError?"(.error "+diagnostic(sys("ENOTDIR"))+")":"(.ok ())";
      const fileRead=action.readError||action.missing?"(.error "+err(action.readError??"ENOENT")+")":"(.ok "+q(action.text??"")+")";
      const term="⟨"+!!action.closed+",checkMode "+q(filename)+" "+!!action.windows+" "+fs+" "+canonical+","+fileRead+","+!!action.closeLate+","+parsed+"⟩";
      const old=stateOf(host),oldText=host.text;
      await host.refresh();
      const next=stateOf(host);
      assert.ok(commits.every(([s,i])=>s===host.text&&i===next));
      const warns=list(warnings,args=>{
        if(args[0] instanceof Error)return "Warning.error "+diagnostic(args[0]);
        return args.length===2?"Warning.failed "+q(args[0])+" "+q(args[1]):"Warning.ignored "+q(args[0])+" "+q(args[1])+" "+q(args[2]);
      });
      const updates=list(notices,([s,k])=>"(Space."+s+","+q(k)+")");
      const badMode=!action.windows&&((action.mode??0o100600)&0o077)!==0;
      const admitted=!action.closed && (!action.statError?!badMode:action.statError==="ENOENT"&&!action.canonicalError);
      assert.equal(calls.includes("read"),admitted);
      assert.equal(calls.includes("parse"),admitted&&!action.readError&&!action.missing&&action.text!==oldText&&!action.closeLate);
      const probes=list(calls.filter(c=>c!=="canonical"),c=>"Probe."+(c==="stat"?"check":c));
      trace.push({term,probes,old:"⟨"+opt(oldText)+","+old+"⟩",after:"⟨"+opt(host.text)+","+next+"⟩",warns,updates});
    }
    histories.push(trace);
  }
  const encoder=fixture(docs.flatMap(d=>d.records.map(([,v])=>v)));
  const stores=docs.map(d=>"(store "+strEntries(d.refs)+" "+list(d.records,([k,v])=>"("+q(k)+","+encoder.tree(v)+")")+")");
  defs.push("private def model : RecordEquality.Heap × List Records := "+encoder.bindings+"(heap,["+stores.join(",")+"])",
    "private def changes (i j : Nat) := let get := fun (k : Nat) => model.2[k]?.getD (store [] []); recordDelta model.1 (get i) (get j)");
  for(const h of histories){
    for(const x of h){
      checks.observe("let o := refresh "+q(filename)+" 0 changes "+x.old+" "+x.term+"; decide (o.cache = "+x.after+" ∧ o.notices = "+x.updates+" ∧ o.warnings = "+x.warns+" ∧ (evaluate "+q(filename)+" 0 "+x.old+" "+x.term+").1 = "+x.probes+")",true);
    }
    checks.observe("decide (finalCache "+q(filename)+" 0 changes "+h[0].old+" "+list(h,x=>x.term)+" = "+h.at(-1).after+")",true);
  }
  // Compare all low nine permission bits for each source platform branch.
  // Keep file type and special bits present so octal diagnostics exercise masking.
  for(const windows of [false,true]){
    let mode=0;
    const native=read(local,["GROUP_OTHER_BITS","isENOENT","assertOwnerOnly"],{
      process:{platform:windows?"win32":"darwin"},stat:async()=>({mode}),canonicalizeWatchPath:async()=>{}
    }).assertOwnerOnly;
    for(let group=0;group<8;group++){
      const observed=[];
      for(let low=0;low<64;low++){
        mode=0o107000+group*64+low;
        try{await native(filename);observed.push("");}catch(e){observed.push(e.message);}
      }
      const span="(List.range 64).map (fun low => match checkMode "+q(filename)+" "+windows+" (.ok ("+(0o107000+group*64)+" + low)) (.ok ()) with | .ok _ => "+q("")+" | .error e => e.message)";
      checks.observe("decide (("+span+") = "+list(observed,q)+")",true);
    }
  }
  for(const positions of [undefined,[],[{line:2,col:5}],[{line:2,col:5},{line:7,col:1}]]){
    for(const message of ["nominal-a","nominal-b"]){
      const e={code:"BAD_INDENT",linePos:positions,message};
      checks.observe("describeIssue "+issue(e)+" == "+q(parse.describeYamlError(e)),true);
    }
  }
  console.log("Credential refresh state, notifications, diagnostics and complete histories:",checks.write());
}
main().catch(e=>{console.error(e);process.exitCode=1;});
