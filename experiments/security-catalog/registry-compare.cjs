// Compare both public-ID collisions and JavaScript object identity.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const fixture = require("./registry-fixture.cjs")(compiler,dsh);
const defs = [
  "open SessionRegistry",
  "private def emptyR : Registry := ⟨fun _ => none,fun _ => none⟩",
  'private def orig : Session := ⟨10,"one",[]⟩',
  'private def other : Session := ⟨20,"two",[]⟩',
  'private def reuse : Session := ⟨30,"one",[]⟩',
  "private def first := (enter emptyR orig 100).getD emptyR",
  "private def current := (enter first other 200).getD emptyR",
  'private def complete (r : Registry) (s : Session) (n : Nat) := let e : SessionRegistry.Entry := ⟨n,s,"complete"⟩; '+
    'Registry.mk (fun k=>if k=s.id then some e else r.slot k) (fun k=>if k=s.objId then some e else r.attachment k)',
];
const check = require("./oracle.cjs").oracle(out,"RegistryObservations","SessionRegistry",defs);
const a={id:"one"}, b={id:"two"}, reuse={id:"one"}, ids=new Map([[a,10],[b,20],[reuse,30]]);
const seen=[];
const store=fixture.create(s=>{
  const live=store.store.get(s.id);
  assert.equal(live.session,s);
  assert.equal(live.announcement,"dispatching");
  seen.push(ids.get(s));
});
const detach=store.enter(a), entry=store.store.get("one");
const releaseB=store.enter(b);
function can(action) { try {action();return true;} catch(error) {
  assert.match(String(error),/already exists|already attached|not live|already announced/);return false;
}}
function delivered(s,model) {
  const count=seen.length, ok=can(()=>store.announce(s));
  assert.equal(seen.length-count,ok?1:0);
  check.observe("("+model+").toList.map (·.objId) |>.toArray",seen.slice(count));
}
check.observe("(enter current reuse 300).isSome",can(()=>store.enter(reuse)));
check.observe("(enter current orig 400).isSome",can(()=>store.enter(a)));
delivered(reuse,"creationArg current reuse");
delivered(b,"creationArg current other");
delivered(b,"creationArg (complete current other 200) other");
delivered(a,"creationArg current orig");
detach();
const releaseNew=store.enter(reuse);
store.detachEntered(entry);
defs.push('private def nextR := (enter (detach current ⟨100,orig,"complete"⟩) reuse 300).getD emptyR',
  'private def afterStale := detach nextR ⟨100,orig,"complete"⟩');
check.observe('((afterStale.slot "one").toList.map (·.session.objId)).toArray',[ids.get(store.store.get("one").session)]);
delivered(a,"creationArg afterStale orig");
delivered(reuse,"creationArg afterStale reuse");
releaseNew();releaseB();
console.log("Recorded "+check.write()+" live registry object and callback observations.");
