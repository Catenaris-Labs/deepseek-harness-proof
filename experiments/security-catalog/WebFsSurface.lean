import WebFsSource
import WebPresetAuthority
import ScopedRegistration

namespace HarnessSecurity.WebFsSurface
open WebFsSource ExecutorEntry

/-- Every declaration of this plugin in the shipped Web presets, including
    the inherited enable/disable conditions in its YAML ancestry. -/
theorem all_rows :
    WebFsSource.rows.map Prod.fst =
      WebPresetRows.rows.filter (fun r => r.provider == "@deepseek-ai/dsh-tool-fs") := rfl

def tools (preset : String) (windows profileContext attachments : Bool) :=
  WebFsSource.rows.flatMap fun (r,cfg) =>
    if r.preset == preset && r.guards.all (WebPresetAuthority.enabled windows profileContext)
    then registrations cfg attachments else []

def images (attached : Bool) : List String := if attached then ["read_image"] else []

theorem stock_tools (preset : String) (windows profileContext attached : Bool)
    (known : preset ∈ WebPresetRows.presetIds) :
    tools preset windows profileContext attached =
      if preset = "minimal" then images attached else ["read"] ++ images attached ++ ["write","edit"] := by
  simp [WebPresetRows.presetIds] at known
  rcases known with rfl | rfl | rfl | rfl <;> cases attached <;> rfl

theorem minimal_image (windows profileContext attached : Bool) (name : String) :
    name ∈ tools "minimal" windows profileContext attached ↔ attached = true ∧ name = "read_image" := by
  cases attached <;> simp [tools,WebFsSource.rows,registrations]

theorem no_patch (preset : String) (windows profileContext attached : Bool)
    (known : preset ∈ WebPresetRows.presetIds) : "apply_patch" ∉ tools preset windows profileContext attached := by
  rw [stock_tools _ _ _ _ known]
  cases attached <;> split <;> decide

/-- For a root batch occurrence with a name in this installer’s list,
    classify the executor and the permission of that slot. Name membership
    alone does not identify which implementation won registration. -/
theorem root_slot (preset : String) (win profile attached : Bool)
    (actor scope native ptc i : Nat) (calls : List Call) (c : Call) (gate : String)
    (q : Approval.Question) (st : Approval.Stages) (p : Instance)
    (found : calls[i]? = some c) (installed : c.name ∈ tools preset win profile attached)
    (seen : rootBody (stock preset scope native ptc) [actor,scope] calls i gate q st = some p) :
    preset ≠ "ptc" ∧ p = ⟨.native,native⟩ ∧
      (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
      (preset = "minimal" → attached = true ∧ c.name = "read_image") := by
  obtain ⟨_,selected,⟨other,pos,may⟩,decision,stages⟩ := stock_body_authorized _ _ _ _ _ _ _ _ _ _ _ seen
  rw [found] at pos
  cases Option.some.inj pos
  have notPtc : preset ≠ "ptc" := by
    intro asPtc
    rw [asPtc] at installed selected
    simp at selected
    rw [← selected] at may
    simp at may
    rw [may,stock_tools "ptc" win profile attached (by decide)] at installed
    cases attached <;> simp [images] at installed
  simp [notPtc] at selected
  exact ⟨notPtc,selected.symm,decision,stages,fun atMin =>
    (minimal_image win profile attached c.name).mp (atMin ▸ installed)⟩

/-- A factory creates a definition object in a context and checks it at
    registration. The index is the factory-selected name, including the
    attachment injection context for read_image. -/
structure Binding where
  context : Nat
  entry : ToolScope.Registration Nat
  checks : ScopedRegistration.Validation

def install (name : String) (binding : Binding) : ScopedRegistration.Install :=
  ⟨binding.context,name,binding.entry,binding.checks⟩

inductive Change
  | fs (attached : Bool) (reached : String → Bool) (binding : String → Binding)
  | external (edit : ScopedRegistration.Edit)

/-- The reached predicate records which registration sites ran in this part of
    the pass. Individual edits can represent partial installation and delayed
    attachment injection interleaved with other plugins or disposals. -/
def edits (preset : String) (win profile : Bool) : Change → List ScopedRegistration.Edit
  | .external edit => [edit]
  | .fs mounted reached binding => ((tools preset win profile mounted).filter reached).map fun name =>
      .install (install name (binding name))

theorem live_registration (preset : String) (win profile : Bool) (scopeFor : Nat → Option Nat)
    (scope : Option Nat) (name : String) (changes : List Change) (slot : ScopedRegistration.Slot)
    (live : ScopedRegistration.localSlot scopeFor scope name 0 none (changes.flatMap (edits preset win profile)) = some slot) :
    (changes.flatMap (edits preset win profile))[slot.token]? = some (.install slot.call) ∧
    scopeFor slot.call.context = scope ∧ slot.call.name = name ∧ slot.call.checks.accepts = true ∧
    ((Change.external (.install slot.call)) ∈ changes ∨
      ∃ mounted reached binding, Change.fs mounted reached binding ∈ changes ∧ reached name = true ∧
        name ∈ tools preset win profile mounted ∧
        slot.call = install name (binding name)) := by
  obtain impossible | ⟨i,atIndex,token,atScope,named,checks,_⟩ :=
    ScopedRegistration.registration_history _ _ _ _ _ _ _ live
  · cases impossible
  simp at token
  refine ⟨token ▸ atIndex,atScope,named,checks,?_⟩
  obtain ⟨change,inHistory,fromChange⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  cases change with
  | external edit =>
    simp [edits] at fromChange
    exact Or.inl (fromChange ▸ inHistory)
  | fs mounted reached binding =>
    obtain ⟨key,mem,eq⟩ := List.mem_map.mp fromChange
    have matchCall := ScopedRegistration.Edit.install.inj eq
    have keyName : key = name := (congrArg ScopedRegistration.Install.name matchCall).trans named
    subst key
    obtain ⟨site,taken⟩ := List.mem_filter.mp mem
    exact Or.inr ⟨mounted,reached,binding,inHistory,taken,site,matchCall.symm⟩

end HarnessSecurity.WebFsSurface
