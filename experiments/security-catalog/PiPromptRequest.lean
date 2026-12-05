import PiPromptFiles
import «PiPromptRequestProgram.types»

namespace HarnessSecurity.PiPromptRequest
open Pure PiPromptFiles

abbrev Fields := List (String × String)
abbrev Patch := List (String × Option String)

/-- The sections that the fixed tool loadout and other context inputs would
    generate. The built-in tool/rule/docs block is omitted on a custom prompt,
    even if its text is identical to the stock preamble. Values are wrapped. -/
structure Context where
  builtin : String
  defaults : Fields
  trailing : Fields

def desired (trusted : Bool) (p g : PairView) (ctx : Context) : Fields :=
  let s := sections trusted p g ctx.builtin
  let custom := (discover trusted p.system g.system).getD ""
  [("preamble",s.preamble)] ++ (if custom.isEmpty then ctx.defaults else []) ++
    s.addendum.toList.map (fun v => ("addendum",v)) ++ ctx.trailing

def diff (prev now : Fields) : Patch :=
  now.filterMap (fun (k,v) => if prev.lookup k = some v then none else some (k,some v)) ++
  prev.filterMap (fun (k,_) => if (now.lookup k).isSome then none else some (k,none))

/-- JS Map.set keeps the original position; deletion followed by reinsertion
    appends. Stock section keys are ordinary non-index names. -/
def applyOne (fs : Fields) (edit : String × Option String) : Fields :=
  match edit.2 with
  | none => fs.filter (fun e => e.1 != edit.1)
  | some v =>
    if (fs.lookup edit.1).isSome then fs.map (fun e => if e.1 = edit.1 then (e.1,v) else e)
    else fs ++ [(edit.1,v)]

inductive Entry where
  | user
  | systemMsg (text : String) (patch : Patch)
  deriving Repr

def current (history : List Entry) : Fields :=
  history.foldl (fun fs entry => match entry with
    | .user => fs
    | .systemMsg _ changes => changes.foldl applyOne fs) []

def prepare (history : List Entry) (now : Fields) : List Entry :=
  match diff (current history) now with
  | [] => []
  | changes => [.systemMsg "" changes]

def joined (parts : List String) : String :=
  String.intercalate promptSeparator (parts.filter (fun s => !s.isEmpty))

def full (text : String) (values : List String) := joined (text :: values)

def updateText (text : String) (patch : Patch) : String :=
  joined (text :: patch.map (fun (k,v) => promptChange k (v.getD "") v.isNone))

def middle (first : Bool) : List Entry → List String
  | [] => []
  | .user :: rest => middle false rest
  | .systemMsg text patch :: rest =>
    let value := if first then full text (patch.filterMap Prod.snd) else updateText text patch
    (if value.isEmpty then [] else [value]) ++ middle false rest

def instructions (model : String) (history : List Entry) : List String :=
  if promptMidstream model then middle true history
  else
    let content := joined (history.filterMap (fun | .systemMsg t _ => some t | .user => none))
    let text := full content ((current history).map Prod.snd)
    if text.isEmpty then [] else [text]

/-- System-role string contents in order at the Chat Completions boundary,
    for user/text-system transcripts, ordinary section names and stock models. -/
def request (model : String) (history : List Entry) (trusted : Bool) (p g : PairView) (ctx : Context) :=
  instructions model (history ++ prepare history (desired trusted p g ctx))

theorem denied_desired (a b g : PairView) (ctx : Context) :
    desired false a g ctx = desired false b g ctx := by
  simp only [desired, denied_discovery, denied_project_noninterference a b g ctx.builtin]

/-- A fixed history gets exactly the same outgoing turn patch, including
    field order and the no-op case. The continuation may retain the history,
    build tool declarations and serialize the full request. Its other inputs
    must be held fixed between the two executions. -/
theorem denied_turn_continuation (history : List Entry) (a b g : PairView) (ctx : Context)
    (send : List Entry → α) :
    send (history ++ prepare history (desired false a g ctx)) =
    send (history ++ prepare history (desired false b g ctx)) := by
  rw [denied_desired a b g ctx]

theorem denied_request (model : String) (history : List Entry) (a b g : PairView) (ctx : Context) :
    request model history false a g ctx = request model history false b g ctx := by
  simp only [request, denied_desired a b g ctx]

theorem cached_request_change_requires_grant (es : List PiTrustCache.Event) (cwd : String)
    (r : PiTrustCache.Receipt) (hit : (PiTrustCache.run {} es).cache cwd = some r)
    (model : String) (history : List Entry) (a b g : PairView) (ctx : Context)
    (changed : request model history (PiTrustCache.verdict r.sample) a g ctx ≠
      request model history (PiTrustCache.verdict r.sample) b g ctx) :
    r.cwd = cwd ∧ PiTrustCache.origin es r ∧
      (r.sample.stored = some true ∨ (r.sample.stored = none ∧
        (r.sample.protectedNow = false ∨ PiTrustCache.consent r.sample))) := by
  obtain ⟨same,origin⟩ := PiTrustCache.cached_origin es cwd r hit
  cases h : PiTrustCache.verdict r.sample with
  | false => exact False.elim (changed (by rw [h]; exact denied_request ..))
  | true => exact ⟨same,origin,(PiTrustCache.allows_iff _).mp h⟩

theorem pro_keeps_prior_leading_text (text : String) (patch : Patch) (tail : List Entry)
    (trusted : Bool) (p g : PairView) (ctx : Context)
    (present : (full text (patch.filterMap Prod.snd)).isEmpty = false) :
    (request "deepseek-v4-pro" (.systemMsg text patch :: tail) trusted p g ctx).head? =
      some (full text (patch.filterMap Prod.snd)) := by
  simp [request,instructions,promptMidstream,middle,present]

theorem flash_sends_at_most_one_system_message (history : List Entry) :
    (instructions "deepseek-flash" history).length ≤ 1 := by
  have mode : promptMidstream "deepseek-flash" = false := by decide
  simp only [instructions, mode, Bool.false_eq_true, ite_false]
  split <;> simp

end HarnessSecurity.PiPromptRequest
