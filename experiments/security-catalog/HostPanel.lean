import HostSettlement

namespace HarnessSecurity.HostPanel
open HostApproval HostSettlement

structure Plan where
  selected : Selection
  attempt : String
  reuseLatest : Bool
  attaching : Bool
  grantPackage : Bool
  joinStarting : Bool
  deriving DecidableEq, Repr

/-- The page coalesces its own in-flight promise; a call that reaches the Host
    uses a null request ID. The Host has a separate map of starting promises. -/
def plan (plugins : String → Option DynamicTools.Plugin) (selected : Selection)
    (pageBusy pending starting : Bool) (active : Option Running) (latest : Option String)
    (minted : String) : Option Plan := do
  guard (!pageBusy)
  let p ← plugins selected.plugin
  guard (p.sessionId == selected.agent)
  let pkg ← p.packages selected.pkg
  guard (!Pure.dtBadMode selected.mode p.current.isSome (p.current == some selected.pkg))
  guard (!pending)
  let run := active.map Running.runId
  let attach := Pure.hsPanelAttach (active.map Running.pkg == some selected.pkg) (latest == run)
  let retained := if attach then latest else none
  let attempt := retained.getD minted
  return ⟨selected,attempt,retained.isSome,run == some attempt,pkg.client,starting⟩

structure Grants where
  packages : String → Bool
  future : Bool

def writeGrant (g : Grants) (p : Plan) : Grants :=
  { g with packages := fun key => (p.grantPackage && key == p.selected.pkg) || g.packages key }

/-- The direct call never writes a plugin-wide grant. -/
theorem version_grant (g : Grants) (p : Plan) (key : String) :
    (writeGrant g p).future = g.future ∧
    ((writeGrant g p).packages key = true ↔
      (p.grantPackage = true ∧ key = p.selected.pkg) ∨ g.packages key = true) := by
  simp [writeGrant]

theorem plan_scope (plugins : String → Option DynamicTools.Plugin) (s : Selection)
    (pageBusy pending starting : Bool) (active : Option Running) (latest : Option String)
    (minted : String) (out : Plan) (ok : plan plugins s pageBusy pending starting active latest minted = some out) :
    ∃ p pkg, plugins s.plugin = some p ∧ p.sessionId = s.agent ∧ p.packages s.pkg = some pkg ∧
      Pure.dtBadMode s.mode p.current.isSome (p.current == some s.pkg) = false ∧
      pageBusy = false ∧ pending = false ∧ out.selected = s ∧
      out.grantPackage = pkg.client ∧ out.joinStarting = starting := by
  cases pageBusy <;> simp [plan] at ok
  cases hp : plugins s.plugin with
  | none => simp [hp] at ok
  | some p =>
    by_cases owner : p.sessionId = s.agent <;> simp [hp,owner] at ok
    cases hk : p.packages s.pkg with
    | none => simp [hk] at ok
    | some pkg =>
      cases hm : Pure.dtBadMode s.mode p.current.isSome (p.current == some s.pkg) <;>
        cases pending <;> simp [hk,hm] at ok
      subst out
      exact ⟨p,pkg,rfl,owner,hk,hm,rfl,rfl,rfl,rfl,rfl⟩

/-- Map iteration order determines which request is returned for a plugin. -/
def pendingFor (entries : List (String × Ticket)) (plugin : String) : Option String :=
  (entries.find? (fun entry => entry.2.plugin == plugin)).map Prod.fst

theorem pending_for_none (entries : List (String × Ticket)) (plugin : String) :
    pendingFor entries plugin = none ↔ ∀ entry ∈ entries, entry.2.plugin ≠ plugin := by
  induction entries with
  | nil => simp [pendingFor]
  | cons entry tail ih =>
    by_cases h : entry.2.plugin = plugin <;> simp [pendingFor,h] at ih ⊢

theorem outstanding_blocks_panel (entries : List (String × Ticket)) (plugins : String → Option DynamicTools.Plugin)
    (s : Selection) (pageBusy starting : Bool) (active : Option Running) (latest : Option String)
    (minted : String) (entry : String × Ticket) (member : entry ∈ entries) (same : entry.2.plugin = s.plugin) :
    plan plugins s pageBusy (pendingFor entries s.plugin).isSome starting active latest minted = none := by
  cases h : plan plugins s pageBusy (pendingFor entries s.plugin).isSome starting active latest minted with
  | none => rfl
  | some out =>
    obtain ⟨_,_,_,_,_,_,_,clear,_⟩ := plan_scope plugins s pageBusy _ starting active latest minted out h
    have absent : pendingFor entries s.plugin = none := by
      cases slot : pendingFor entries s.plugin with
      | none => rfl
      | some id => simp [slot] at clear
    exact False.elim (((pending_for_none ..).mp absent entry member) same)

inductive Button where
  | selected | switchPackage | active | retry | rollback
  deriving DecidableEq, Repr

def Button.index : Button → Int
  | .selected => 0 | .switchPackage => 1 | .active => 2 | .retry => 3 | .rollback => 4

/-- Captured inventory values when a mounted panel action runs. Buttons which
    use optional package IDs are rendered only when those IDs exist. -/
structure Inventory where
  agent : String
  plugin : String
  selected : String
  selectedRecord : String
  active : String
  next : String
  current : Option String
  selectedClient : Bool
  nextClient : Bool
  currentClient : Bool

def buttonSelection (b : Button) (i : Inventory) : Selection :=
  let k := b.index
  let mode := Pure.hsSelectedMode i.current.isSome (some i.selected != i.current)
  ⟨i.agent,i.plugin,Pure.hsButtonPackage k i.selected i.selectedRecord i.active i.next (i.current.getD ""),
    Pure.hsButtonMode k mode i.current.isSome⟩

def buttonHasClient (b : Button) (i : Inventory) : Bool :=
  Pure.hsButtonClient b.index i.selectedClient i.nextClient i.currentClient

theorem button_package (b : Button) (i : Inventory) :
    (buttonSelection b i).pkg = match b with
      | .selected => i.selected | .switchPackage => i.selectedRecord | .active => i.active
      | .retry => i.next | .rollback => i.current.getD "" := by
  cases b <;> rfl

theorem button_handoff (b : Button) (i : Inventory) (plugins : String → Option DynamicTools.Plugin)
    (pageBusy pending starting : Bool) (active : Option Running) (latest : Option String)
    (minted : String) (out : Plan)
    (admitted : plan plugins (buttonSelection b i) pageBusy pending starting active latest minted = some out) :
    ∃ p pkg, plugins i.plugin = some p ∧ p.sessionId = i.agent ∧
      p.packages (buttonSelection b i).pkg = some pkg ∧ out.selected = buttonSelection b i ∧
      out.grantPackage = pkg.client ∧ pending = false := by
  obtain ⟨p,pkg,hp,owner,hk,_,_,clear,hout,hg,_⟩ :=
    plan_scope plugins (buttonSelection b i) pageBusy pending starting active latest minted out admitted
  exact ⟨p,pkg,hp,owner,hk,hout,hg,clear⟩

inductive StartSource
  | existing
  | fresh (attempt : String) (attaching : Bool)
  deriving DecidableEq, Repr

def startSource (p : Plan) : StartSource :=
  if p.joinStarting then .existing else .fresh p.attempt p.attaching

theorem existing_promise (plugins : String → Option DynamicTools.Plugin) (s : Selection)
    (pageBusy pending : Bool) (active : Option Running) (latest : Option String)
    (minted : String) (out : Plan) (ok : plan plugins s pageBusy pending true active latest minted = some out) :
    startSource out = .existing := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,joined⟩ := plan_scope plugins s pageBusy pending true active latest minted out ok
  simp [startSource,joined]

/-- settleUserRun first obtains the plugin owned by the supplied Agent. The
    active run is read at settlement, after the browser has loaded its code. -/
def directSettle (owners : String → Option String) (runs : Runs) (s : Selection) (r : HostSettlement.Reply) : Change :=
  if owners s.plugin == some s.agent then change none (runs s.plugin) r else .keep

theorem direct_commit (owners : String → Option String) (runs : Runs) (s : Selection) (id pkg : String) :
    directSettle owners runs s (.success id) = .commit pkg ↔
      owners s.plugin = some s.agent ∧ ∃ a, runs s.plugin = some a ∧ a.runId = id ∧ a.pkg = pkg := by
  by_cases owned : owners s.plugin = some s.agent <;> simp [directSettle,owned]
  cases hr : runs s.plugin with
  | none => simp [change]
  | some a => by_cases same : a.runId = id <;> simp [change,same]

end HarnessSecurity.HostPanel
