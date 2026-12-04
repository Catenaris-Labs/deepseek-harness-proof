// Expected results come from the pinned transcript and Responses modules.
// Only message rendering and strict-schema compilation are supplied to Lean.
// The oracle never supplies a selected/converted list.
const assert = require("node:assert/strict");
const {literal,oracle} = require("./oracle.cjs");

function createTranscriptFixture(api,term,out,matchesArgs) {
  const checks = oracle(out,"PiTranscriptObservations","PiTranscript",[
    "open PiBody PiTranscript",matchesArgs,
    "private def parsed (s : String) := (Lean.Json.parse s).toOption.get!",
  ]);
  function attempt(fn) {
    try { return fn(); } catch { return undefined; }
  }
  function lookup(cases) {
    return "(fun arg => " + cases.map(([arg,result]) =>
      "if matchesArgs [arg] [" + term(arg) + "] then " +
      (result === undefined ? "none" : "(some " + term(result) + ")") + " else ").join("") + "none)";
  }
  function ops(args,withInput) {
    const [model,context,providers,options] = args;
    const tools = context.messages.filter(m=>m.role==="system").flatMap(m=>m.toolsAdded??[]);
    const schemas = [];
    for (const t of tools) {
      if (t.constrainedSampling?.type==="json_schema" || options?.toolOptions?.strict===true)
        schemas.push([t.parameters,attempt(()=>api.makeStrictJsonSchema(t.parameters))]);
    }
    const input = withInput ? "(fun a b c d => if matchesArgs [a,b,c,d] [" + args.map(term).join(",") +
      "] then " + term(api.convertResponsesMessages(model,context,providers,options)) +
      ' else (Value.str "unmatched render input"))' : "(fun _ _ _ _ => Value.undef)";
    return "(⟨"+[input,lookup(schemas)].join(",")+"⟩ : PiTranscript.RenderOps)";
  }
  function compare() {
    const tool=(name,n,config)=>({name,description:"version "+n,parameters:{type:"object",
      properties:{s:{type:"string"}}},...(config?{constrainedSampling:config}:{})});
    const sys=(added=[],removed=[])=>({role:"system",timestamp:1,content:"",toolsAdded:added,
      toolsRemoved:removed.map(name=>({name}))});
    const a=tool("a",1), b=tool("b",1), c=tool("c",1), a2=tool("a",2);
    const other={role:"user",timestamp:2,content:"public",toolsAdded:[b],toolsRemoved:[{name:"a"}]};
    const histories=[[],[other],[sys([a,b]),other],[other,sys([a,b]),sys([c])],
      [sys([a,b]),sys([a2,c])],[sys([a,b]),sys([] ,["a"]),sys([a2]),sys([c])],
      [sys([a,b]),sys([a2],["a"]),sys([c])],[sys([b]),other,sys([a,a2]),sys([c])],
      [sys([],["absent"]),sys([a]),sys([],["a"]),other],[sys([a,b]),sys([b],["b","a"]),sys([a2,c])]];
    for (const systemPrompt of [undefined,"","public policy"])
      for (const tools of [undefined,[],[a,b]]) {
        const context={systemPrompt,tools,messages:[other,sys([a2],["b"])]};
        checks.observe("((normalizeContext "+term(context)+").json == parsed "+
          literal(JSON.stringify(api.normalizeContext(context)))+")",true);
      }
    const model={api:"openai-responses",provider:"openai",id:"test",reasoning:false,input:["text"]};
    const providers=new Set(["openai"]);
    for (const messages of histories) {
      for (const mid of [false,true]) for (const additional of [false,true]) for (const search of [false,true]) {
        const context={messages},options={supportsMidConvoSystemMessages:mid,supportsAdditionalTools:additional,supportsToolSearch:search};
        const normalized=api.resolveTranscript(context,mid), support=api.getResponsesToolSupport(options);
        const raw=api.resolveTranscriptTools(normalized.messages,support).requestTools;
        const actual=api.prepareResponsesPrompt(model,context,providers,options).requestTools;
        const ctx=term(context), opts=term(options);
        checks.observe("((Value.arr ((selected "+ctx+" "+opts+").map Prod.snd)).json == parsed "+literal(JSON.stringify(raw))+")",true);
        const rendered=ops([model,context,providers,options],false);
        checks.observe("(((prepare "+rendered+" Value.undef "+ctx+" Value.undef "+opts+").get \"requestTools\").json == parsed "+
          literal(JSON.stringify(actual))+")",true);
      }
    }
    const strict=tool("strict",1,{type:"json_schema",strict:"require"});
    const bad={...strict,parameters:{type:"object",additionalProperties:true}};
    const prefer={...bad,constrainedSampling:{type:"json_schema",strict:"prefer"}};
    const grammar=tool("grammar",1,{type:"grammar",variants:{openai_regex:"abc"}});
    grammar.parameters.required=["s"];
    assert.equal(api.convertResponsesTools([grammar],{supportsOpenAIGrammarTools:true})[0].type,"custom");
    const invalid={...grammar,constrainedSampling:{type:"grammar",variants:{}}};
    const whitespace=String.fromCodePoint(0xfeff,0x2005,0x2028);
    const grammars=[
      grammar,invalid,
      {...grammar,constrainedSampling:{type:"grammar",variants:{openai_lark:"  grammar  ",openai_regex:"regex"}}},
      {...grammar,constrainedSampling:{type:"grammar",variants:{openai_lark:whitespace,openai_regex:" rx "}}},
      {...grammar,constrainedSampling:{type:"grammar",variants:{openai_lark:"\u0085",openai_regex:"rx"}}},
      ...[{}, {type:"string"}, {type:"object",required:["s","t"]},
        {type:"object",required:["s"],properties:{s:{type:"number"}}},
        {type:"object",required:["s"],properties:{}}].map(parameters=>({...grammar,parameters})),
    ];
    for(const tool of grammars) {
      const g=attempt(()=>api.resolveGrammarConstrainedSampling(tool,true));
      const expr="PiTranscript.grammar "+term(tool);
      if(g===undefined) checks.observe("("+expr+").isNone",true);
      else checks.observe("(("+expr+").map Value.json == some (parsed "+literal(JSON.stringify(g))+"))",true);
    }
    for (const t of [a,strict,bad,prefer,grammar,invalid]) {
      for (const toolOptions of [{},{supportsStrictMode:false},{supportsOpenAIGrammarTools:true},
        {strict:true,toolSearchResult:true},{strict:null,supportsOpenAIGrammarTools:true}]) {
        const options={toolOptions},context={messages:[sys([t])]};
        const result=attempt(()=>api.convertResponsesTools([t],toolOptions)[0]);
        const rendered=ops([model,context,providers,options],false);
        const expr="convert "+rendered+" "+term(toolOptions)+" "+term(t);
        if (result===undefined) checks.observe("("+expr+").isNone",true);
        else checks.observe("(("+expr+").map Value.json == some (parsed "+literal(JSON.stringify(result))+"))",true);
      }
    }
    return checks.write();
  }
  return {ops,compare};
}
module.exports={createTranscriptFixture};
