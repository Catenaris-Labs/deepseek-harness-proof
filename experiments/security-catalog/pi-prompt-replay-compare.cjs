// Prompt payloads are paired with their source occurrence, independently of
// the replayed ordering. Fixtures use short ASCII call IDs on DeepSeek.
const {oracle} = require("./oracle.cjs");
module.exports = function replayFixture(out, defs) {
  const check = oracle(out,"PiPromptReplayObservations","PiPromptReplay",defs);
  const text = text => ({type:"text",text});
  const call = (id,name="read") => ({type:"toolCall",id,name,arguments:{path:"note"}});
  const assistant = (calls,stopReason="toolUse",model="deepseek-v4-pro",blocks=[]) => ({
    role:"assistant",provider:"deepseek",api:"openai-completions",model,stopReason,
    content:[...blocks,...calls],timestamp:10
  });
  const result = (id, body="answer") => ({role:"toolResult",toolCallId:id,toolName:"read",
    isError:false,content:[text(body)],timestamp:12});
  const user = {role:"user",content:"next",timestamp:14};
  const tool = {name:"read",description:"read a fixture",parameters:{type:"object",properties:{}}};
  const a = {role:"system",content:"earlier",toolsAdded:[tool],sections:{preamble:"intro",addendum:"note"},timestamp:4};
  const b = {role:"system",content:"",sections:{addendum:null,cwd:"replaced"},timestamp:11};
  const c = {role:"system",content:"",sections:{preamble:"new",addendum:"again"},timestamp:13};
  const histories = [
    [a,assistant([call("a")]),b,result("a"),c,user],
    [assistant([call("a"),call("b")]),a,result("b"),b,user],
    [assistant([call("a")]),a,b],
    [assistant([call("a"),call("a","search")]),b,result("a"),c],
    [assistant([call("a")],"aborted"),a,user,b],
    [assistant([],"error"),assistant([],"aborted"),a],
    [assistant([],"stop"),a],
    [result("orphan"),a],
    [assistant([call("call|one")],"toolUse","other"),a,result("call|one"),c],
    [assistant([call("call|one"),call("call_one")],"toolUse","other"),a,result("call_one"),b],
    [user,assistant([call("a")]),b,assistant([call("a")],"error"),c,result("a")],
    [a,assistant([],"stop","deepseek-flash",[text("assistant text")]),b],
    [assistant([call("x")]),a,result("x","Updated system prompt section"),b,assistant([call("y")]),c],
    [a,result("orphan"),b,user,assistant([call("x")]),c]
  ];
  const str = JSON.stringify;
  function entry(m,i) {
    switch(m.role) {
      case "user": case "system": return "(."+m.role+" "+i+")";
      case "toolResult": return "(.result "+i+" "+str(m.toolCallId)+" "+str(m.toolName)+")";
      case "assistant": {
        const src = "⟨"+[m.provider,m.api,m.model].map(str).join(",")+"⟩";
        const calls = m.content.filter(block=>block.type==="toolCall")
          .map(tc=>"⟨"+str(tc.id)+","+str(tc.name)+"⟩");
        return "(.assistant "+i+" "+src+" "+str(m.stopReason)+" ["+calls.join(",")+"])";
      }
      default: throw Error("unexpected role " + m.role);
    }
  }
  function observe(model,history,term,received,transformed) {
    const clauses = history.flatMap((m,i) => {
      if (m.role !== "system") return [];
      const patch = Object.entries(m.sections).map(([k,v])=>"("+str(k)+","+
        (v === null ? "none" : "(some "+str(v)+")")+")");
      return ["| "+i+" => ("+str(m.content)+",["+patch.join(",")+"])"];
    });
    const data = "(fun "+clauses.join(" ")+' | _ => ("",[]))';
    const target = "⟨"+[model.provider,model.api,model.id].map(str).join(",")+"⟩";
    const adapt = '(some (fun _ _ (id : String) => id.replace "|" "_"))';
    const historyTerm = "["+history.map(entry).join(",")+"]";
    const run = "(PiReplay.replay "+target+" "+adapt+" "+historyTerm+")";
    check.observe("(PiPromptReplay.emittedIds "+run+").toArray",
      transformed.filter(row => row.role === "system").map(row => row.ordinal));
    const first = transformed[0];
    check.observe("(PiPromptReplay.firstSystem "+run+").toList.toArray",
      first?.role === "system" ? [first.ordinal] : []);
    const actual = received.filter(m=>m.role==="system").map(m=>str(m.content));
    check.observe("PiPromptReplay.request "+target+" "+adapt+" "+historyTerm+" "+data+" "+term+
      " opts == ["+actual.join(",")+"]",true);
  }
  return {histories,observe,finish:()=>check.write()};
};
