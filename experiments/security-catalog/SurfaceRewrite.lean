import ToolRecord
import «SurfaceRewriteProgram.types»

namespace HarnessSecurity.SurfaceRewrite
open Lean Fork

/-- A visible row retains the original payload used by DSH's history lookup. -/
structure Node where
  seq : Nat
  tag : String
  payload : Json
  deriving Inhabited, BEq

def Node.ofEvent (seq : Nat) (event : Json) : Node := ⟨seq, kind event, data event⟩

/-- Both object spreads receive records on the validated tool/result path. -/
def outsideContent (payload : Json) : Json :=
  payload.setObjVal! "message" ((val payload "message").setObjVal! "content" .null)

structure Range where
  before : List Node
  removed : List Node
  after : List Node

def splitRange (nodes : List Node) (start stop : Nat) : Option Range := do
  let first ← nodes.findIdx? (fun n => n.seq == start)
  let last ← nodes.findIdx? (fun n => n.seq == stop)
  guard (first ≤ last)
  match nodes.drop first with
  | [] => none
  | x :: xs => return ⟨nodes.take first, x :: xs.take (last - first), xs.drop (last - first)⟩

theorem split_facts (nodes : List Node) (a b : Nat) (r : Range)
    (ok : splitRange nodes a b = some r) :
    nodes = r.before ++ (r.removed ++ r.after) ∧ r.removed ≠ [] := by
  unfold splitRange at ok
  cases i : nodes.findIdx? (fun n => n.seq == a) with
  | none => simp [i] at ok
  | some first =>
    cases j : nodes.findIdx? (fun n => n.seq == b) with
    | none => simp [i,j] at ok
    | some last =>
      by_cases order : first ≤ last
      · cases tail : nodes.drop first with
        | nil => simp [i,j,order,tail] at ok
        | cons x xs =>
          simp [i,j,order,tail] at ok
          subst r
          simpa [tail] using (List.take_append_drop first nodes).symm
      · simp [i,j,order] at ok

def headTag (nodes : List Node) := (nodes.head?.map Node.tag).getD ""

def headAllowed (r : Range) (next : Node) : Bool :=
  Pure.surfRewritePastHead r.before.length || Pure.surfRewriteUnprotected (headTag r.removed) ||
    !Pure.surfRewriteBadHead next.tag r.removed.length

def toolAllowed (r : Range) (next : Node) : Bool :=
  Pure.surfRewriteNonTool next.tag || (!Pure.surfRewriteBadCount r.removed.length && r.removed.all (fun old =>
    !Pure.surfRewriteWrongTarget old.tag && !Pure.surfRewriteChanged (outsideContent old.payload == outsideContent next.payload)))

def allowed (r : Range) (next : Node) (refs : List Nat) : Bool :=
  r.removed.all (fun n => refs.contains n.seq) && toolAllowed r next && headAllowed r next

def replace (nodes : List Node) (a b : Nat) (next : Node) (refs : List Nat) : Option (List Node) := do
  let r ← splitRange nodes a b
  guard (allowed r next refs)
  return r.before ++ next :: r.after

theorem replacement_witness (nodes out : List Node) (a b : Nat) (next : Node) (refs : List Nat)
    (ok : replace nodes a b next refs = some out) :
    ∃ r, splitRange nodes a b = some r ∧ nodes = r.before ++ (r.removed ++ r.after) ∧
      out = r.before ++ next :: r.after ∧ (∀ n ∈ r.removed, n.seq ∈ refs) ∧
      toolAllowed r next = true ∧ headAllowed r next = true := by
  unfold replace at ok
  cases split : splitRange nodes a b with
  | none => simp [split] at ok
  | some r =>
    by_cases h : allowed r next refs = true
    · simp [split,h] at ok
      obtain ⟨⟨cited,tool⟩,head⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
      exact ⟨r,rfl,(split_facts _ _ _ _ split).1,ok.symm,by simpa using cited,tool,head⟩
    · simp [split,h] at ok

theorem tool_result_payload (r : Range) (next : Node) (tool : next.tag = "tool/result")
    (ok : toolAllowed r next = true) :
    ∃ old, r.removed = [old] ∧ old.tag = "tool/result" ∧ outsideContent old.payload == outsideContent next.payload := by
  cases h : r.removed with
  | nil => simp [toolAllowed,tool,h,Pure.surfRewriteNonTool,Pure.surfRewriteBadCount] at ok
  | cons old rest =>
    cases rest with
    | nil =>
      simpa [toolAllowed,tool,h,Pure.surfRewriteNonTool,Pure.surfRewriteBadCount,Pure.surfRewriteWrongTarget,Pure.surfRewriteChanged] using ok
    | cons x xs =>
      simp [toolAllowed,tool,h,Pure.surfRewriteNonTool,Pure.surfRewriteBadCount] at ok
      omega

theorem protected_replacement (r : Range) (next : Node) (atHead : r.before = [])
    (system : headTag r.removed = "system/message") (ok : headAllowed r next = true) :
    next.tag = "system/message" ∧ r.removed.length = 1 := by
  simpa [headAllowed,atHead,system,Pure.surfRewritePastHead,Pure.surfRewriteUnprotected,Pure.surfRewriteBadHead] using ok

/-- Effective actions after DSH's metadata checks and projection dispatch.
    A projection can change rendered messages, but its plan keeps node identities. -/
inductive Action where
  | keep
  | append (next : Node)
  | rewrite (start stop : Nat) (next : Node) (refs : List Nat)

def step (nodes : List Node) : Action → Option (List Node)
  | .keep => some nodes
  | .append next => some (nodes ++ [next])
  | .rewrite a b next refs => replace nodes a b next refs

theorem step_preserves_system (nodes out : List Node) (act : Action)
    (system : headTag nodes = "system/message") (ok : step nodes act = some out) :
    headTag out = "system/message" := by
  cases act with
  | keep =>
    have eq : nodes = out := Option.some.inj ok
    rwa [← eq]
  | append next =>
    simp [step] at ok
    subst out
    cases nodes <;> simp_all [headTag]
  | rewrite a b next refs =>
    obtain ⟨r, splitEq, old, changed, _, _, head⟩ := replacement_witness _ _ _ _ _ _ ok
    rw [old] at system
    rw [changed]
    cases before : r.before with
    | cons x xs => simpa [before,headTag] using system
    | nil =>
      cases removed : r.removed with
      | nil =>
        exact False.elim ((split_facts _ _ _ _ splitEq).2 removed)
      | cons x xs =>
        have s : headTag r.removed = "system/message" := by simpa [before,removed,headTag] using system
        simpa [before,headTag] using (protected_replacement r next before s head).1

def replay (nodes : List Node) (actions : List Action) := actions.foldlM step nodes

theorem replay_preserves_system (actions : List Action) (nodes out : List Node)
    (system : headTag nodes = "system/message") (ok : replay nodes actions = some out) :
    headTag out = "system/message" := by
  induction actions generalizing nodes with
  | nil =>
    have eq : nodes = out := Option.some.inj ok
    rwa [← eq]
  | cons a rest ih =>
    change (step nodes a >>= fun ns => replay ns rest) = some out at ok
    obtain ⟨ns,one,more⟩ := Option.bind_eq_some_iff.mp ok
    exact ih ns (step_preserves_system _ _ _ system one) more

/-- JSON normalizes -0 to 0. These positions retain the signs read by JS. -/
structure Context where
  negativeBounds : List Nat := []
  negativeSources : List Nat := []
  /-- Outcomes of registered projection callbacks: none means no registration. -/
  projection : Nat → Option Bool := fun _ => none

def earlier (v : Json) (pos : Nat) : Option Nat := do
  let n ← v.getNat?.toOption
  guard (n ≤ 9007199254740991 ∧ n < pos)
  return n

def sources (ctx : Context) (pos : Nat) (e : Json) : Option (List Nat) := do
  if !ToolRecord.own e "sourceEventSeqs" then return []
  guard (kind e != "assistant/message" && !ctx.negativeSources.contains pos)
  let xs ← (val e "sourceEventSeqs").getArr?.toOption
  let refs ← xs.toList.mapM (fun x => earlier x pos)
  guard (!refs.isEmpty && decide refs.Nodup)
  return refs

def metadata (ctx : Context) (pos : Nat) (e : Json) : Option Action := do
  let tag := kind e
  if Pure.trRole tag == "" then
    let opaqueRow := !(Pure.surfRewriteKnown).contains tag && val e "ignorable" == Json.bool true
    guard (opaqueRow || (!ToolRecord.own e "surfaceOp" && !ToolRecord.own e "sourceEventSeqs"))
    return .keep
  let refs ← sources ctx pos e
  let n := Node.ofEvent pos e
  let op := val e "surfaceOp"
  if op == Json.str "append" then return .append n
  let fields ← op.getObj?.toOption
  guard (fields.size == 3 && txt op "op" == "replace" && !ctx.negativeBounds.contains pos)
  let first ← earlier (val op "startSeq") pos
  let last ← earlier (val op "endSeq") pos
  return .rewrite first last n refs

/-- The caller supplies already envelope-checked rows and developer-header evidence.
    Projection effects on rendered message bytes are outside this node-order model. -/
def action (ctx : Context) (pos : Nat) (e : Json) : Option Action := do
  guard ((val e "seq").getNat?.toOption == some pos)
  let a ← metadata ctx pos e
  match ctx.projection pos with
  | some true => return .keep
  | some false => none
  | none =>
    guard (!(Pure.surfRewriteReserved).contains (kind e))
    return a

def runFrom (ctx : Context) (pos : Nat) (nodes : List Node) : List Json → Option (List Node)
  | [] => some nodes
  | e :: es => do
    let a ← action ctx pos e
    let ns ← step nodes a
    runFrom ctx (pos+1) ns es

theorem run_append (ctx : Context) (xs ys : List Json) (pos : Nat) (nodes : List Node) :
    runFrom ctx pos nodes (xs ++ ys) =
      ((runFrom ctx pos nodes xs) >>= fun ns => runFrom ctx (pos + xs.length) ns ys) := by
  induction xs generalizing pos nodes with
  | nil => simp [runFrom]
  | cons e xs ih =>
    simp only [List.cons_append,runFrom,List.length_cons]
    cases action ctx pos e with
    | none => rfl
    | some a =>
      change (step nodes a >>= fun ns => runFrom ctx (pos+1) ns (xs ++ ys)) =
        ((step nodes a >>= fun ns => runFrom ctx (pos+1) ns xs) >>= fun ns =>
          runFrom ctx (pos+(xs.length+1)) ns ys)
      cases step nodes a with
      | none => rfl
      | some ns => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (pos+1) ns

theorem history_preserves_system (ctx : Context) (pos : Nat) (events : List Json) (nodes out : List Node)
    (system : headTag nodes = "system/message") (ok : runFrom ctx pos nodes events = some out) :
    headTag out = "system/message" := by
  induction events generalizing pos nodes with
  | nil =>
    have eq : nodes = out := Option.some.inj ok
    rwa [← eq]
  | cons e rest ih =>
    obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ns,one,more⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ (step_preserves_system _ _ _ system one) more

end HarnessSecurity.SurfaceRewrite
