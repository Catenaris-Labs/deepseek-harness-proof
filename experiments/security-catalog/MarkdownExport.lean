import Proofs

namespace HarnessSecurity.MarkdownExport
open Pure

structure Failure where
  isError : Bool
  hasCode : Bool
  code : String
  privateMessage : String

structure Response where
  status : Nat
  body : String
  deriving DecidableEq, Repr

inductive Read
  | session (sid : String)
  | stat (sid : String)
  deriving DecidableEq, Repr

def sanitized (e : Failure) : Response :=
  if markdownNotFound e.isError e.hasCode e.code then ⟨404,markdownAbsent⟩ else ⟨500,markdownFailed⟩

/-- Inputs after URL parsing and authentication. For a noncancelled request
the renderer may itself throw. An absent persistence service adds no metadata read. -/
def route (id : Option String) (queryAvailable : Bool) (snapshot : String → Except Failure α)
    (stat : Option (String → Except Failure (Option String))) (render : α → Option String → Except Failure String) :
    List Read × Response :=
  match id with
  | none => ([],⟨400,markdownInvalid⟩)
  | some sid =>
    if sid.isEmpty then ([],⟨400,markdownInvalid⟩) else
    if !queryAvailable then ([],⟨500,markdownUnavailable⟩) else
    match snapshot sid with
    | .error e => ([.session sid],sanitized e)
    | .ok events =>
      let metadata := stat.map (· sid)
      let response := do
        let path ← metadata.getD (.ok none)
        render events path
      ([.session sid] ++ (if metadata.isSome then [.stat sid] else []),match response with | .error e => sanitized e | .ok body => ⟨200,body⟩)

theorem other_sessions_private (id : String) (q : Bool) (s t : String → Except Failure α)
    (a b : Option (String → Except Failure (Option String))) (r : α → Option String → Except Failure String)
    (sameEvents : s id = t id) (sameLocation : a.map (· id) = b.map (· id)) :
    route (some id) q s a r = route (some id) q t b r := by simp [route,sameEvents,sameLocation]

theorem reads_bound_to_request (id : Option String) (q : Bool) (s : String → Except Failure α)
    (a : Option (String → Except Failure (Option String))) (r : α → Option String → Except Failure String)
    (event : Read) (seen : event ∈ (route id q s a r).1) :
    ∃ sid, id = some sid ∧ (event = .session sid ∨ event = .stat sid) := by
  cases id with
  | none => simp [route] at seen
  | some sid =>
    refine ⟨sid,rfl,?_⟩
    cases h : sid.isEmpty <;> cases q <;> cases hs : s sid <;> cases a <;> simp_all [route]

theorem failure_message_private (e : Failure) (text : String) :
    sanitized {e with privateMessage := text} = sanitized e := rfl

end HarnessSecurity.MarkdownExport
