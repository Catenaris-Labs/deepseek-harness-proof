import Presets
import JsText
import WebPermissionData
import «CommandProgram.types»

namespace HarnessSecurity.WebPermissionCommand
open Presets Remote

/-- Restrict CommandRuntime.parseCommand to the effective stock permission
definition. Its delimiter is narrower than the subsequent JS trim. -/
def raw (line : String) : Option String := do
  let head := "/" ++ Pure.permissionCommandName
  if !line.startsWith head then none else
    let suffix := line.toList.drop head.length
    if suffix.head?.all (fun c => [' ','\t','\r','\n'].contains c) then some (.ofList suffix) else none

structure Request where
  sid : String
  line : String

structure Live where
  sid : String
  objectId : Nat
  views : Reads
  currentApproval : String

abbrev Registry := String → Option Live

inductive Lifecycle
  | enter (agentId : String) (live : Live)
  | removed (sid : String)

/-- Actual deletions occur after the runtime's ownership and announcement
checks. Deleting a slot never creates a new binding. -/
def registryStep (r : Registry) : Lifecycle → Registry
  | .enter k live =>
    if k != live.sid || (r k).isSome then r else fun key => if key = k then some live else r key
  | .removed k => fun key => if key = k then none else r key

def keyed (r : Registry) := ∀ key live, r key = some live → live.sid = key

private theorem preserves_key (r : Registry) (ok : keyed r) (op : Lifecycle) : keyed (registryStep r op) := by
  intro key val found
  cases op with
  | removed k =>
    by_cases isKey : key = k <;> simp [registryStep,isKey] at found
    exact ok _ _ found
  | enter k v =>
    by_cases blocked : (k != v.sid || (r k).isSome) = true
    · exact ok _ _ (by simpa [registryStep,blocked] using found)
    · by_cases isKey : key = k
      · simp [registryStep,blocked,isKey] at found
        subst val
        simp at blocked
        exact blocked.1.symm.trans isKey.symm
      · exact ok _ _ (by simpa [registryStep,blocked,isKey] using found)

theorem registry_keys (ops : List Lifecycle) : keyed (ops.foldl registryStep (fun _ => none)) := by
  have general (r : Registry) (initial : keyed r) : keyed (ops.foldl registryStep r) := by
    induction ops generalizing r with
    | nil => exact initial
    | cons x xs ih => exact ih _ (preserves_key _ initial x)
  exact general _ (by intro k s h; contradiction)

structure Environment where
  owner : Bool
  available : Bool
  before : IdGroups
  after : IdGroups
  lookup : String → Option Live
  policy : Request → Snapshot
  presets : List (String × Bundle)
  defaults : Bundle
  auto : Bool
  admitAuto : Bool
  stockDefinition : Bool
  cancelled : Bool
  startCommitted : Bool
  hasAttachments : Bool
  capacity : Nat

structure Trace where
  start : Option (Nat × String) := none
  edits : List (Nat × Event) := []

def endpoint := "commands/execute"

def allowed (env : Environment) (req : Request) :=
  gate env.owner endpoint (resources req.sid env.before env.after) env.available (env.policy req)

def plan (env : Environment) (live : Live) (name : String) (b : Bundle) : List Event :=
  (changes (derive env.presets env.auto env.defaults live.views.forName) name
    (effective env.defaults live.views.forKnobs) b).filter fun e => match e with
      | .policy newPolicy => Pure.commandSwitchesApproval live.currentApproval newPolicy
      | _ => true

/-- An available, effective stock /permission command on the registered agent
identified by the gateway's agentId. capacity bounds the actually committed
prefix if a synchronous write or later settlement fails. -/
def entered (env : Environment) (req : Request) :=
  allowed env req && env.stockDefinition && !env.cancelled && env.startCommitted

def advertised (env : Environment) :=
  (env.presets.map Prod.fst ++ (if env.auto then ["auto"] else [])).toArray

def editable (env : Environment) (name : String) :=
  !env.hasAttachments && (Pure.permissionCommandRoute name (advertised env) == "apply") &&
    (name != "auto" || env.admitAuto)

theorem handler_reaches_apply (name : String) (names : Array String) :
    Pure.permissionCommandRoute name names = "apply" ↔ name ≠ "" ∧ name ∈ names := by
  by_cases empty : name = "" <;> by_cases member : name ∈ names <;>
    simp_all [Pure.permissionCommandRoute]

def trace (env : Environment) (req : Request) : Trace :=
  if !entered env req then {} else
    match env.lookup req.sid,raw req.line with
    | some live,some tail =>
      let name := JsText.trim tail
      let edits := if editable env name then (resolve env.presets env.auto name).toList.flatMap
        (fun b => ((plan env live name b).take env.capacity).map (live.objectId, ·)) else []
      ⟨some (live.objectId,tail),edits⟩
    | _,_ => {}

private theorem write_trace (env : Environment) (req : Request) (id : Nat) (e : Event)
    (w : (id,e) ∈ (trace env req).edits) :
    ∃ live tail bundle, env.lookup req.sid = some live ∧ raw req.line = some tail ∧
      allowed env req = true ∧ env.stockDefinition = true ∧ env.cancelled = false ∧
      env.startCommitted = true ∧ env.hasAttachments = false ∧ id = live.objectId ∧
      (trace env req).start = some (id,tail) ∧
      resolve env.presets env.auto (JsText.trim tail) = some bundle ∧
      editable env (JsText.trim tail) = true ∧ e ∈ plan env live (JsText.trim tail) bundle := by
  cases gate : entered env req with
  | false => simp [trace,gate] at w
  | true =>
    cases lookup : env.lookup req.sid with
    | none => simp [trace,gate,lookup] at w
    | some live =>
      cases parsed : raw req.line with
      | none => simp [trace,gate,lookup,parsed] at w
      | some tail =>
        cases edits : editable env (JsText.trim tail) with
        | false => simp [trace,gate,lookup,parsed,edits] at w
        | true =>
          cases catalog : resolve env.presets env.auto (JsText.trim tail) with
          | none => simp [trace,gate,lookup,parsed,edits,catalog] at w
          | some b =>
            simp [trace,gate,lookup,parsed,edits,catalog] at w
            obtain ⟨v,origin,eq⟩ := List.mem_map.mp (List.mem_of_mem_take w)
            obtain ⟨ident,rfl⟩ := Prod.mk.inj eq
            simp [entered] at gate
            have permitted := edits
            simp [editable] at edits
            refine ⟨live,tail,b,rfl,rfl,gate.1.1.1,gate.1.1.2,gate.1.2,gate.2,
              edits.1.1,ident.symm,?_,catalog,permitted,origin⟩
            simp [trace,entered,gate,lookup,parsed,ident]

theorem command_write_authority (env : Environment) (req : Request) (id : Nat) (e : Event)
    (w : (id,e) ∈ (trace env req).edits) :
    ∃ live tail b, env.lookup req.sid = some live ∧ raw req.line = some tail ∧ id = live.objectId ∧
      (trace env req).start = some (id,tail) ∧ env.hasAttachments = false ∧
      (env.owner = true ∨ (env.available = true ∧ ∃ i, permittedAt (env.policy req) endpoint i (session req.sid))) ∧
      resolve env.presets env.auto (JsText.trim tail) = some b ∧
      (JsText.trim tail ∈ advertised env ∧ (JsText.trim tail = "auto" → env.admitAuto = true)) ∧
      (e = .preset (JsText.trim tail) ∨ e = .sandbox b.sandbox ∨
        (e = .policy b.approval ∧ live.currentApproval ≠ b.approval)) := by
  obtain ⟨live,tail,b,lookup,parsed,gateOK,_,_,_,attachments,oid,run,selected,canEdit,member⟩ := write_trace _ _ _ _ w
  have access : env.owner = true ∨ (env.available = true ∧ ∃ i, permittedAt (env.policy req) endpoint i (session req.sid)) := by
    cases h : env.owner with
    | true => exact Or.inl rfl
    | false => exact Or.inr (ordinary_gate_covers_session endpoint (by decide) _ _ _ _ _
        (by simpa [allowed,h] using gateOK))
  have original := List.mem_filter.mp member
  have values := (changes_exact_values _ _ _ _ e).mp original.1
  refine ⟨live,tail,b,lookup,parsed,oid,run,attachments,access,selected,?_,?_⟩
  · simp [editable,handler_reaches_apply] at canEdit
    exact ⟨canEdit.1.2.2,by intro auto; simpa [auto] using canEdit.2⟩
  · rcases values with hp | hs | ha
    · exact Or.inl hp.2
    · exact Or.inr (Or.inl hs.2)
    · have eq := ha.2
      subst e
      exact Or.inr (Or.inr ⟨rfl,by simpa [Pure.commandSwitchesApproval] using original.2⟩)

theorem command_session_binding (env : Environment) (req : Request) (id : Nat) (e : Event)
    (ops : List Lifecycle) (registry : env.lookup = ops.foldl registryStep (fun _ => none))
    (w : (id,e) ∈ (trace env req).edits) :
    ∃ live, env.lookup req.sid = some live ∧ live.sid = req.sid ∧ id = live.objectId := by
  obtain ⟨live,_,_,lookup,_,ident,_⟩ := command_write_authority _ _ _ _ w
  exact ⟨live,lookup,registry_keys ops _ _ (registry ▸ lookup),ident⟩

theorem completed_switch_installs_bundle (env : Environment) (req : Request) (tail : String)
    (live : Live) (b : Bundle) (admitted : entered env req = true)
    (lookup : env.lookup req.sid = some live) (parsed : raw req.line = some tail)
    (eligible : editable env (JsText.trim tail) = true)
    (selected : resolve env.presets env.auto (JsText.trim tail) = some b)
    (coherent : live.currentApproval = (effective env.defaults live.views.forKnobs).approval)
    (allWritten : (plan env live (JsText.trim tail) b).length ≤ env.capacity) :
    effective env.defaults (((trace env req).edits.map Prod.snd).foldl applyEvent live.views.forKnobs) = b := by
  have full : plan env live (JsText.trim tail) b =
      changes (derive env.presets env.auto env.defaults live.views.forName) (JsText.trim tail)
        (effective env.defaults live.views.forKnobs) b := by
    unfold plan
    apply List.filter_eq_self.mpr
    intro event member
    cases event <;> try rfl
    rename_i policy
    have origin := (changes_exact_values _ _ _ _ _).mp member
    simp at origin
    simp [Pure.commandSwitchesApproval,coherent,origin.1,origin.2,Ne.symm]
  rw [show (trace env req).edits.map Prod.snd = plan env live (JsText.trim tail) b by
    simp [trace,admitted,lookup,parsed,eligible,selected,List.take_of_length_le allWritten]]
  rw [full]
  exact successful_switch_installs_bundle _ _ _ _ _

/-- Complete command/run data plus the committed preset edits; names and
arguments use the stock command definition. The command ID is supplied by
the runtime's allocator and held fixed when comparing two executions. -/
def observed (env : Environment) (req : Request) (commandId : String) :=
  let t := trace env req
  (t.start.map (fun item => WebPermissionData.start commandId Pure.permissionCommandName item.2), t.edits)

theorem admitted_roles_same_journal (env : Environment) (req : Request) (commandId : String)
    (permitted : allowed {env with owner := false} req = true) :
    observed {env with owner := true} req commandId = observed {env with owner := false} req commandId := by
  have own : allowed {env with owner := true} req = true := by simp [allowed,gate]
  simp [observed,trace,entered,own,permitted,editable,advertised,plan]

end HarnessSecurity.WebPermissionCommand
