import TerminalAccessSource
import WebPresetAuthority

namespace HarnessSecurity.TerminalAccess
open TerminalAccessSource

/-- References denote JS object identities, including the backend session
    object. The user-visible Agent.id is never compared by expectOwned. -/
structure Record where
  owner : Nat
  backend : Nat
  closing : Bool
  active : Bool

structure Handoff where
  backend : Nat
  op : Op
  argument : Nat
  deriving DecidableEq

instance : BEq Handoff := ⟨fun a b => decide (a = b)⟩

def busy (r : Record) : Busy → Bool
  | .closing => r.closing
  | .active => r.active

/-- The observation occurs before executing the backend method. A backend
    throw or a rejected promise after submission cannot undo a handoff. -/
def issue (sessions : String → Option Record) (owner : Nat) (id : String) (op : Op) (argument : Nat) :=
  (sessions id).bind fun r =>
    if r.owner == owner && !(guards op).any (busy r) then some (Handoff.mk r.backend op argument) else none

theorem issued_iff (sessions : String → Option Record) (owner : Nat) (id : String) (op : Op)
    (argument : Nat) (h : Handoff) :
    issue sessions owner id op argument = some h ↔
      ∃ r, sessions id = some r ∧ r.owner = owner ∧ (∀ g ∈ guards op, busy r g = false) ∧
        h = ⟨r.backend,op,argument⟩ := by
  cases lookup : sessions id with
  | none => simp [issue,lookup]
  | some r =>
    simp only [issue,lookup,Option.bind_some,Option.some.injEq,exists_eq_left']
    by_cases same : r.owner = owner <;> cases op <;> cases c : r.closing <;> cases a : r.active <;>
      simp [same, guards, busy, c, a, eq_comm (a := h)]

theorem other_owner (sessions : String → Option Record) (owner : Nat) (id : String) (op : Op)
    (argument : Nat) (r : Record) (recorded : sessions id = some r) (different : r.owner ≠ owner) :
    issue sessions owner id op argument = none := by simp [issue,recorded,different]

theorem send_exclusive (r : Record) :
    (∀ g ∈ guards .startSend, busy r g = false) ↔ r.closing = false ∧ r.active = false := by
  simp [guards,busy]

theorem duplicate_close (sessions : String → Option Record) (owner : Nat) (id : String)
    (argument : Nat) (r : Record) (recorded : sessions id = some r) (inFlight : r.closing = true) :
    issue sessions owner id .kill argument = none := by simp [issue,recorded,guards,busy,inFlight]

/-- The stock minimal preset declares exactly the matching persistent shell
    provider on either platform, alongside the common service. -/
theorem minimal_providers (windows profileContext : Bool) :
    "@deepseek-ai/dsh-terminal" ∈ WebPresetAuthority.providers "minimal" windows profileContext ∧
    ("@deepseek-ai/dsh-tool-bash-persistent" ∈ WebPresetAuthority.providers "minimal" windows profileContext ↔ windows = false) ∧
    ("@deepseek-ai/dsh-tool-pwsh-persistent" ∈ WebPresetAuthority.providers "minimal" windows profileContext ↔ windows = true) := by
  cases windows <;> cases profileContext <;> decide

end HarnessSecurity.TerminalAccess
