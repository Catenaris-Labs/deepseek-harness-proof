// Observe capture, append to the child, and replay using the stock methods.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {literal,oracle} = require("./oracle.cjs");
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const functions = ["captureDelegatedPolicyOverrides","appendDelegatedPolicyOverrides"];
const {captureDelegatedPolicyOverrides,appendDelegatedPolicyOverrides} = load(
  declarations(file("subagent/subagent/src/child-agent.ts"),functions),"({"+functions.join(",")+"})");
const apply = load(declarations(file("interaction/permission-presets/src/index.ts"),["applyPermissionEvent"]),
  "applyPermissionEvent");
const check = oracle(out,"DelegationObservations","Delegation");
const opt = x => x == null ? "none" : "(some "+literal(x)+")";
const event = '(fun (e : Presets.Event) => match e with '+
  '| .sandbox m => #["sandbox/mode",m] | .policy p => #["approval/policy",p] | .preset n => #["permission/preset",n] '+
  '| .endSeed => #["session/end-seed",""] | .unrelated => #["other",""])';
const seeds = [
  {preset:null,sandbox:null,approval:null,seeded:false},
  {preset:"workspace-write",sandbox:"workspace-write",approval:"ask",seeded:true}
];
for (const name of [undefined,"auto","danger-full-access","workspace-write","read-only","custom"]) {
  for (const mode of [undefined,"read-only","workspace-write","danger-full-access"]) {
    for (const approval of [false,true]) {
      const session={id:"parent"};
      const checked = v => input => {assert.equal(input,session);return v;};
      const services={
        permissionPresets:name===undefined ? undefined : {current:checked(name)},
        sandboxPolicy:mode===undefined ? undefined : {overrideOf:checked(mode)},
        approval:approval ? {} : undefined
      };
      const captured=captureDelegatedPolicyOverrides({session,ctx:{get:id=>services[id]}});
      const term="(Delegation.capture "+opt(name)+" "+opt(mode)+" "+approval+")";
      for (const seed of seeds) {
        const log=[];
        let state=seed;
        const child={append(type,data) {
          if (type!=="permission/preset") assert.equal(data.source,"delegation");
          log.push([type,data.mode ?? data.policy ?? data.preset]);
          state=apply(state,{type,data});
        }};
        appendDelegatedPolicyOverrides(child,captured);
        const s="⟨"+[opt(seed.preset),opt(seed.sandbox),opt(seed.approval),seed.seeded].join(",")+"⟩";
        check.observe("(Delegation.writes "+term+" |>.map "+event+").toArray",log);
        const actual=[state.preset,state.sandbox,state.approval].map(x=>x??"");
        check.observe("(let s := Delegation.replay "+s+" "+term+'; #[s.preset.getD "",s.sandbox.getD "",s.approval.getD "",toString s.seeded])',
          [...actual,String(state.seeded)]);
      }
    }
  }
}
console.log("Recorded "+check.write()+" local delegation observations for Lean.");
