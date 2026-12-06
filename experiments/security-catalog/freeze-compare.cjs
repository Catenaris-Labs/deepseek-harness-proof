// Observe real Object.freeze and Object.keys calls. The instrumented function
// forwards both to the host intrinsics; other than these bindings its code is
// the pinned deepFreeze declaration. The pristine run is checked separately.
const assert = require("node:assert/strict");

module.exports = ({source,load,declarations,copy,lines,check}) => {
  let freezeCall, keyCall;
  const traced = load(declarations(source,["deepFreeze"]),"deepFreeze",{Object:{
    defineProperty:Object.defineProperty,
    freeze(node) {freezeCall(node);return Object.freeze(node);},
    keys(node) {const ks=Object.keys(node);keyCall(node,ks);return ks;},
  }});
  const q=JSON.stringify, list=xs=>"["+xs.join(",")+"]";
  let attempted=0, graphs=0;
  function trace(root,ids) {
    const marks=[],keys=new Map();
    freezeCall=node=>{
      assert.ok(ids.has(node));
      marks.push(ids.get(node));
    };
    keyCall=(node,actual)=>keys.set(ids.get(node),actual);
    assert.equal(traced(root),root);
    return {marks,keys};
  }
  function order(name,keys) {
    lines.push("private def "+name+" : SnapshotFreeze.Enumeration");
    for (const [n,ks] of keys) lines.push("  | "+n+" => "+list(ks.map(q)));
    lines.push("  | _ => []");
  }
  // Attempt ordinary changes via live references, irrespective of whether a
  // node belongs to the caller. This is only used on detached JSON values.
  function attempt(root) {
    const nodes=new Set();
    function visit(x) {
      if (!x || typeof x !== "object" || nodes.has(x)) return;
      nodes.add(x);
      for (const k of Object.keys(x)) visit(x[k]);
    }
    visit(root);
    for (const node of nodes) {
      assert.ok(Object.isFrozen(node));
      const key=Object.keys(node)[0] ?? "unused";
      const had=Object.hasOwn(node,key);
      assert.equal(Reflect.set(node,key,"changed"),false);
      assert.equal(Reflect.defineProperty(node,"extra",{value:7,enumerable:true}),false);
      assert.equal(Reflect.deleteProperty(node,key),!had);
      attempted+=3;
    }
    return nodes;
  }
  function snapshot(i,root,ids,paths,observe,early) {
    // The unmodified freeze has already returned on this graph.
    const held=early ?? attempt(root);
    const {marks,keys}=trace(root,ids);
    order("keys"+i,keys);
    const state="s"+i, ks="keys"+i;
    lines.push("private def freeze"+i+" (s : State) := SnapshotFreeze.run s.heap "+ks+
      " (SnapshotFreeze.fuelBound s "+ids.base+" "+ks+") (SnapshotFreeze.startFreeze s.root)");
    check("("+state+".bind freeze"+i+") == some "+list(marks.toReversed()));
    // JSON own numeric keys can be enumerated in host order. Check membership
    // against the fields accumulated independently from the copy events.
    check("("+state+".map (fun s => "+list([...keys.keys()])+".all (fun n => decide (("+ks+" n).Perm (s.heap n).keys)))) == some true");
    const writes=list([...held].map(node=>"("+ids.get(node)+",changed)"));
    check("("+state+".bind (fun s => (freeze"+i+" s).map (fun done_ => p"+i+
      ".map (inspect s (SnapshotFreeze.changes done_ s.heap "+writes+"))))) == some "+list(paths.map(p=>q(observe(p)))));
    graphs++;
  }
  function standalone() {
    // The helper itself also accepts cyclic graphs and deliberately skips a
    // live AbortSignal. An independent array of rows specifies the Lean input.
    const layouts=[
      [[1],[0]], [[1,2],[2],[]], [[1,1,2],[2],[1]], [[1,2],[2],"signal"], [[1],[],[2]], [[]],
    ];
    layouts.forEach((layout,i)=>{
      const nodes=layout.map(v=>v==="signal" ? new AbortController().signal : []);
      const ids=new Map(nodes.map((x,n)=>[x,n]));
      layout.forEach((edges,n)=>{if (edges !== "signal") for(const x of edges) nodes[n].push(nodes[x]);});
      copy.deepFreeze(nodes[0]);
      const actual=nodes.map(n=>Object.isFrozen(n));
      const {marks,keys}=trace(nodes[0],ids);
      const name="general"+i, ks=name+"Keys";
      lines.push("private def "+name+" : Heap");
      layout.forEach((edges,n)=>{
        const rowKeys=edges==="signal" ? [] : edges.map((_,j)=>String(j));
        const values=edges==="signal" ? "none" : edges.map((x,j)=>'if k = "'+j+'" then some (.ref '+x+') else ').join("")+"none";
        lines.push("  | "+n+" => ⟨"+q(edges==="signal"?"signal":"array")+",(fun "+
          (rowKeys.length?"k":"_")+" => "+values+"),"+list(rowKeys.map(q))+"⟩");
      });
      lines.push("  | _ => ⟨\"object\",(fun _ => none),[]⟩");
      order(ks,keys);
      const run="(SnapshotFreeze.run "+name+" "+ks+" 64 (SnapshotFreeze.startFreeze (some (.ref 0))))";
      check(run+" == some "+list(marks.toReversed()));
      check("("+run+".map (fun done_ => (List.range "+nodes.length+").map done_.contains)) == some "+list(actual));
    });
    console.log("Freeze comparison:",graphs,"snapshots,",layouts.length,"additional graphs,",attempted,"ordinary writes/deletes");
  }
  return {attempt,snapshot,standalone};
};
