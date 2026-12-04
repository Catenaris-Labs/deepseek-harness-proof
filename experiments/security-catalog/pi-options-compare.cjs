// Exercise the actual pinned functions with synthetic process/filesystem inputs.
// The read callback below cannot access the host environment or filesystem.
const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,root);
const {term,leanString,simulatedEnvironment,optionTerm:option,entriesTerm:entries}=require("./pi-body-compare.cjs");
const {oracle}=require("./oracle.cjs");
const ai=n=>file("ai/src/"+n+".ts");
const get=(tree,names)=>load(declarations(tree,names),"({"+names.join(",")+"})");
const cache=get(ai("api/openai-prompt-cache"),["OPENAI_PROMPT_CACHE_KEY_MAX_LENGTH","clampOpenAIPromptCacheKey"]);
const levels=get(ai("models"),["EXTENDED_THINKING_LEVELS","getSupportedThinkingLevels","clampThinkingLevel"]);
const order=levels.EXTENDED_THINKING_LEVELS;
const checks=oracle(out,"PiOptionObservations","PiBodyHelpers",[
  "open PiBody",
  'private def asText (v : Value) := match v with | .str s => s | _ => "<absent>"',
  'private def profile (n : Nat) (reason : Bool) : Value := .obj [("reasoning",.bool reason),("thinkingLevelMap",.obj ((piLevels.toList.zipIdx).filterMap fun (s,i) => match n / (3^i) % 3 with | 0 => none | 1 => some (s,.null) | _ => some (s,.str "mapped")))]',
  'private def choices (n : Nat) (reason : Bool) := let m := profile n reason; String.intercalate "|" [String.intercalate "," (available m), String.intercalate "," ((piLevels.toList ++ ["unknown"]).map fun s => asText (clampLevel m (.str s)))]',
  'private def traces (env : Option Entries) (bun : Bool) (cache : Option Entries) : List (String × Value × Option String) → List (Array String)',
  '  | [] => []',
  '  | (name,s,raw)::rest => let r := envRead ⟨env,bun,cache,raw⟩ name s; #[r.1.getD "<absent>",toString (cache.isNone && r.2.isSome),toString r.2.isSome] :: traces env bun r.2 rest',
]);
for(const key of [undefined,"","id","x".repeat(64),"a".repeat(63)+"😀end","😀".repeat(66),"a".repeat(63)+"e\u0301"]){
  const expected=cache.clampOpenAIPromptCacheKey(key);
  checks.observe("asText (cacheKey "+term(key)+")",expected??"<absent>");
}
for(const reasoning of [false,true]){
  const count=reasoning?3**order.length:1;
  for(let start=0;start<count;start+=27){
    const rows=[];
    for(let i=start;i<Math.min(start+27,count);i++){
      let mask=i;const map={};
      for(const name of order){const digit=mask%3;mask=Math.floor(mask/3);if(digit)map[name]=digit===1?null:"mapped";}
      const model={reasoning,thinkingLevelMap:map};
      const allowed=levels.getSupportedThinkingLevels(model);
      const chosen=[...order,"unknown"].map(s=>levels.clampThinkingLevel(model,s));
      rows.push(allowed.join(",")+"|"+chosen.join(","));
    }
    checks.observe("((List.range "+rows.length+").map (fun i => choices ("+start+"+i) "+reasoning+")).toArray",rows);
  }
}
const envTree=ai("utils/provider-env");
const code=envTree.statements.filter(n=>!n.importClause).map(n=>n.getText()).join("\n");
function history(env,bun,steps) {
  let raw,reads=0;
  const read=()=>{
    reads++;
    if(raw===undefined)throw Error("inaccessible fixture");return raw;
  };
  const source=simulatedEnvironment(load,code,env,bun,read);
  const rows=[],cases=[];
  for(const [name,scope,content] of steps){
    raw=content;const before=reads;
    const value=source.getProviderEnvValue(name,scope);
    rows.push([value??"<absent>",String(reads!==before),String(source.initialized())]);
    cases.push("("+leanString(name)+","+term(scope)+","+option(raw,leanString)+")");
  }
  checks.observe("(traces "+option(env,entries)+" "+bun+" none ["+cases.join(",")+"]).toArray",rows);
}
const disk="broken\0=invalid\0PI_CACHE_RETENTION=first\0OTHER=a=b\0PI_CACHE_RETENTION=long\0EMPTY=\0";
for(const proc of [undefined,{}, {OTHER:"fixture"}, {PI_CACHE_RETENTION:""}, {PI_CACHE_RETENTION:"short"}]){
  for(const bun of [false,true]){
    for(const first of [undefined,disk]){
      history(proc,bun,[["PI_CACHE_RETENTION",{PI_CACHE_RETENTION:"override"},first],
        ["PI_CACHE_RETENTION",{PI_CACHE_RETENTION:""},first],["OTHER",undefined,"OTHER=changed"],
        ["EMPTY",{},disk],["missing",{},disk],["PI_CACHE_RETENTION",{},"PI_CACHE_RETENTION=changed"]]);
    }
  }
}
console.log("Pi cache, environment histories and exhaustive thinking-level table groups:",checks.write());
