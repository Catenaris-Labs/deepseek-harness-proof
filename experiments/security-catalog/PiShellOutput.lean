import PiPowerShellAuthority
import PiShellOutputFile

namespace HarnessSecurity.PiShellOutput
open PiInvocation PiStockSession

def Shell.tool (s : Session) : Shell → Tool
  | .bash => original s .bash
  | .powershell => PiPowerShellAuthority.definition s

/-- Run the stock dispatcher on the selected model or nested tool list. The
    output history is sampled from that call's callback, indexed by its
    validated argument token. An override has a different implementation. -/
def issued (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (sh : Shell)
    (join : String → String → String) (events : Nat → List Event) : List Request :=
  let selected := PiStockRead.sourceTools cfg (base s ++ extra) o
  match enter selected.1 selected.2 c g codec ready with
  | none => []
  | some e =>
    if e.tool.name = (sh.tool s).name ∧ extra.reverse.find? (fun t => t.name == (sh.tool s).name) = none
    then sourceTrace join sh none (events e.args) else []

theorem dispatch_agrees (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (sh : Shell)
    (join : String → String → String) (events : Nat → List Event) :
    PiBuiltinDispatch.requests (sh.tool s).name extra (fun a => trace join sh none (events a))
      (observe cfg s extra o c g codec ready h) = issued cfg s extra o c g codec ready sh join events := by
  unfold PiBuiltinDispatch.requests issued
  rw [observed_entry]
  cases en : enter (PiStockRead.sourceTools cfg (base s ++ extra) o).1
      (PiStockRead.sourceTools cfg (base s ++ extra) o).2 c g codec ready <;> simp [en,trace_translation]

/-- Both dispatch routes choose the registered stock factory and its checked
    arguments. Each resulting namespace request has the callback certificate
    for that very execution's output accumulator. -/
theorem authorized (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (sh : Shell) (join : String → String → String) (events : Nat → List Event) (req : Request)
    (seen : req ∈ issued cfg s extra o c g codec ready sh join events) :
    ∃ e, (observe cfg s extra o c g codec ready h).entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s extra o c g codec e (sh.tool s) ∧
      ∃ prior ev tail, events e.args = prior ++ ev :: tail ∧ permits join sh (before join sh prior) ev req := by
  have factory : (base s).reverse.find? (fun t => t.name == (sh.tool s).name) = some (sh.tool s) := by
    cases sh <;> rfl
  rw [← dispatch_agrees _ _ _ _ _ _ _ _ h] at seen
  obtain ⟨e,entry,auth,hit⟩ := PiBuiltinDispatch.request_authority _ _ _ _ _ _ _ _ _ _ factory _ _ seen
  exact ⟨e,entry,auth,origin _ _ _ _ hit⟩

theorem veto_no_files (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (sh : Shell)
    (join : String → String → String) (events : Nat → List Event)
    (installed : g.hook = true) (veto : g.blocked = true) :
    issued cfg s extra o c g codec ready sh join events = [] := by
  rw [← dispatch_agrees _ _ _ _ _ _ _ _ h]
  exact PiBuiltinDispatch.veto_excludes_requests _ _ _ _ _ _ _ _ _ installed veto _ _

theorem resumed_file (cfg : Config) (s : Session) (extra : List Tool) (initial : List String)
    (newActive : String → Bool) (parts : List (List Char)) (present nonempty : Bool)
    (fresh : Lean.Json) (uuid : Nat → String) (fuel : Nat) (route : PiRestoredResources.Route)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (out : Outcome)
    (sh : Shell) (join : String → String → String) (events : Nat → List Event) (req : Request)
    (restored : PiRestoredResources.resume cfg s extra newActive initial parts present nonempty fresh
      uuid fuel route c g codec ready h = some out)
    (seen : req ∈ PiBuiltinDispatch.requests (sh.tool s).name extra (fun a => trace join sh none (events a)) out) :
    ∃ disk back e, PiRestoredResources.opened parts present nonempty fresh uuid = some disk ∧
      PiRestoredResources.branch disk fuel = some back ∧ out.entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s extra (PiRestoredResources.origin
        (PiRestoredResources.policy cfg s extra newActive) initial back.reverse route) c g codec e (sh.tool s) ∧
      ∃ prior ev tail, events e.args = prior ++ ev :: tail ∧ permits join sh (before join sh prior) ev req := by
  have factory : (base s).reverse.find? (fun t => t.name == (sh.tool s).name) = some (sh.tool s) := by
    cases sh <;> rfl
  obtain ⟨disk,back,e,file,walk,entry,auth,hit⟩ := PiBuiltinDispatch.resumed_request_authority
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ factory _ _ _ restored seen
  exact ⟨disk,back,e,file,walk,entry,auth,origin _ _ _ _ hit⟩

end HarnessSecurity.PiShellOutput
