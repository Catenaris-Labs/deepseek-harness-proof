import DefaultPreset
import «SettingsViewProgram.types»

namespace HarnessSecurity.SettingsView
open Pure

/-- Defined scalar fields are represented by their JSON encoding. The entire
    value, base and user layers of the stock flat form are projected independently. -/
abbrev Layer := String → Option String
abbrev Fields := List (String × String)
def publicFields (layer : Layer) : Fields :=
  settingsPublicFields.toList.filterMap fun name => (layer name).map fun value => (name,value)

def replaceKey (f : String → String) (layer : Layer) : Layer := fun name =>
  if name = settingsSecretField then (layer name).map f else layer name

theorem replacement_keeps_public_fields (f : String → String) (layer : Layer) :
    publicFields (replaceKey f layer) = publicFields layer := by
  unfold publicFields
  apply List.filterMap_congr
  intro name mem
  have different : name ≠ settingsSecretField := by
    rintro rfl
    simp [settingsSecretField,settingsPublicFields] at mem
  simp [replaceKey,different]

theorem replacement_keeps_presence (f : String → String) (layer : Layer) :
    ((replaceKey f layer) settingsSecretField).isSome = (layer settingsSecretField).isSome := by
  simp [replaceKey]

/-- Equality of the supported ordinary JSON fingerprints is structural: publicPart
    includes the fiber identity, schema, ordered raw keys and all other serialized values.
    The optional literal occupies a fixed field position in that skeleton. -/
structure Raw where
  publicPart : String
  literal : Option String
  deriving DecidableEq, Repr

def rawMap (f : String → String) (r : Raw) := {r with literal := r.literal.map f}

theorem raw_map_injective (f : String → String) (h : Function.Injective f) : Function.Injective (rawMap f) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ eq
  cases x <;> cases y <;> simp_all [rawMap, Function.Injective.eq_iff h]

structure Frame where
  raw : Raw
  auto : Bool
  /-- First schema ID available when volatileForm builds this scalar form. -/
  schemaStart : Nat
  value : Layer
  base : Layer
  user : Layer

structure Leaf where
  name : String
  uid : Nat
  typeName : String
  metadata : String
  deriving DecidableEq, Repr

/-- Each leaf has its own reference. The final object reference carries the
    field-name-to-UID dictionary and its default empty object. -/
structure Form where
  uid : Nat
  rootType : String
  rootMetadata : String
  children : List Leaf
  deriving DecidableEq, Repr

def stockForm (start : Nat) : Form :=
  let definitions := settingsSchemaNames.toList.zip (settingsSchemaTypes.toList.zip settingsSchemaMetadata.toList)
  ⟨start+definitions.length,"object","{\"default\":{}}",definitions.zipIdx.map
    (fun ((name,kind,attributes),i) => ⟨name,start+i,kind,attributes⟩)⟩

structure View where
  ns : String
  auto : Bool
  schema : Form
  value : Fields
  base : Fields
  user : Fields
  applies : String
  secrets : List (List String × Bool)
  revision : Nat
  deriving DecidableEq, Repr

def view (s : Frame) (revision : Nat) : View :=
  ⟨settingsSearchNs,s.auto,stockForm s.schemaStart,publicFields s.value,publicFields s.base,publicFields s.user,"live",
    [([settingsSecretField],(s.value settingsSecretField).isSome)],revision⟩

def changeFrame (f : String → String) (s : Frame) : Frame :=
  {s with raw := rawMap f s.raw, value := replaceKey f s.value, base := replaceKey f s.base, user := replaceKey f s.user}

theorem all_three_layers_redacted (s : Frame) (rev : Nat) (a b c : String → String) :
    view {s with value := replaceKey a s.value, base := replaceKey b s.base, user := replaceKey c s.user} rev =
      view s rev := by simp [view,replacement_keeps_public_fields,replacement_keeps_presence]

structure Memory where
  raw : Option Raw
  auto : Bool
  rev : Nat
  deriving DecidableEq, Repr

structure Output where
  descriptor : Option View
  notice : Option (String × Nat)
  deriving DecidableEq, Repr

/-- None input covers an absent/inactive entry or a form with no volatile fields.
    Retain the last revision through a removal. An unseen entry has no Memory. -/
def step (mem : Option Memory) (read : Option Frame) : Option Memory × Output :=
  match read with
  | none =>
    match mem with
    | some m =>
      if m.raw.isSome then
        let rev := DefaultPreset.revisionAfter m.rev true
        (some {m with raw := none,rev},⟨none,some (settingsSearchNs,rev)⟩)
      else (mem,⟨none,none⟩)
    | none => (none,⟨none,none⟩)
  | some s =>
    let same := mem.any fun m => m.raw == some s.raw
    let rev := mem.elim 0 fun m => DefaultPreset.revisionAfter m.rev (!same)
    let notify := settingsChangedNotice same (mem.any fun m => m.auto == s.auto)
    (some ⟨some s.raw,s.auto,rev⟩,⟨some (view s rev),if notify then some (settingsSearchNs,rev) else none⟩)

def history (m : Option Memory) : List (Option Frame) → List Output
  | [] => []
  | s :: ss => let next := step m s; next.2 :: history next.1 ss

def changeMemo (f : String → String) (m : Memory) := {m with raw := m.raw.map (rawMap f)}

private theorem same_changed_raw (f : String → String) (inj : Function.Injective f) (r : Option Raw) (s : Raw) :
    (r.map (rawMap f) == some (rawMap f s)) = (r == some s) := by
  apply Bool.eq_iff_iff.mpr
  cases r <;> simp [(raw_map_injective f inj).eq_iff]

theorem step_substitution (f : String → String) (inj : Function.Injective f) (m : Option Memory) (s : Option Frame) :
    step (m.map (changeMemo f)) (s.map (changeFrame f)) =
      ((step m s).1.map (changeMemo f),(step m s).2) := by
  cases s with
  | none =>
    cases m with
    | none => rfl
    | some m => cases m with | mk raw auto rev => cases raw <;> rfl
  | some s =>
    have views (rev : Nat) : view (changeFrame f s) rev = view s rev := by
      simp [view,changeFrame,replacement_keeps_public_fields,replacement_keeps_presence]
    cases m with
    | none => simp [step,changeMemo,changeFrame,view,replacement_keeps_public_fields,replacement_keeps_presence]
    | some m =>
      simp only [step,Option.map_some,Option.any_some,Option.elim_some,changeMemo,changeFrame,
        same_changed_raw f inj]
      simp [view,replacement_keeps_public_fields,replacement_keeps_presence]

theorem complete_read_history (f : String → String) (inj : Function.Injective f) (m : Option Memory)
    (reads : List (Option Frame)) :
    history (m.map (changeMemo f)) (reads.map (Option.map (changeFrame f))) = history m reads := by
  induction reads generalizing m with
  | nil => rfl
  | cons s ss ih => simp only [List.map_cons,history,step_substitution f inj,ih]

structure Envelope where
  writable : Bool
  hasDocument : Bool
  namespaces : List View
  deriving DecidableEq, Repr

/-- Stock account and search slots, with the other namespaces represented by
    their already-produced ordered views. An invisible account form produces no slot. -/
def envelope (before after : List View) (account : Option View) (o : Output) : Envelope :=
  ⟨true,true,before ++ (if settingsAccountHasForm then account.toList else []) ++ o.descriptor.toList ++ after⟩

theorem batch_and_notices_preserved (f : String → String) (inj : Function.Injective f) (m : Option Memory)
    (reads : List (Option Frame)) (before after : List View) (a b : Option View) :
    (history (m.map (changeMemo f)) (reads.map (Option.map (changeFrame f)))).map
      (fun o => (envelope before after a o,o.notice)) =
    (history m reads).map (fun o => (envelope before after b o,o.notice)) := by
  rw [complete_read_history f inj]
  rfl

/-- A settings mutation reads the revision privately inside the locked change, describes
    again after edit, then the controller releases only the requested redacted namespace.
    Notifications can be emitted by any of those reads. -/
def release (requested : Option String) (o : Output) : Output :=
  {o with descriptor := requested.bind (fun ns => o.descriptor.filter (fun v => v.ns == ns))}

def writeReads (mem : Option Memory) : List (Option String × Option Frame) → List Output
  | [] => []
  | (ns,s) :: rest =>
    let next := step mem s
    release ns next.2 :: writeReads next.1 rest

theorem private_read_has_only_notice (o : Output) : release none o = ⟨none,o.notice⟩ := rfl

theorem successful_write_reply_is_requested (ns : String) (o : Output) (v : View)
    (reply : (release (some ns) o).descriptor = some v) : o.descriptor = some v ∧ v.ns = ns := by
  simpa [release,Option.filter_eq_some_iff] using reply

theorem all_write_reads_substitution (f : String → String) (inj : Function.Injective f) (m : Option Memory)
    (schedule : List (Option String × Option Frame)) :
    writeReads (m.map (changeMemo f)) (schedule.map (fun (ns,s) => (ns,s.map (changeFrame f)))) =
    writeReads m schedule := by
  induction schedule generalizing m with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨ns,s⟩
    simp only [List.map_cons,writeReads,step_substitution f inj,ih]

theorem account_omitted : settingsAccountHasForm = false := rfl

theorem unchanged_fingerprint_no_notice (s : Frame) (rev : Nat) :
    (step (some ⟨some s.raw,s.auto,rev⟩) (some s)).2 = ⟨some (view s rev),none⟩ := by
  simp [step,DefaultPreset.revisionAfter,settingsChangedNotice]

theorem changed_fingerprint_is_observable (s : Frame) (prior : Raw) (rev : Nat) (ne : prior ≠ s.raw)
    (room : rev < 2^53) :
    (step (some ⟨some prior,s.auto,rev⟩) (some s)).2 =
      ⟨some (view s (rev+1)),some (settingsSearchNs,rev+1)⟩ := by
  have h : rev < 9007199254740992 := room
  simp [step,ne,DefaultPreset.revisionAfter,settingsChangedNotice,h]

theorem changing_only_key_is_observable (s : Frame) (oldKey newKey : String)
    (rev : Nat) (new : s.raw.literal = some newKey)
    (changed : oldKey ≠ newKey) (room : rev < 2^53) :
    (step (some ⟨some {s.raw with literal := some oldKey},s.auto,rev⟩) (some s)).2.notice =
      some (settingsSearchNs,rev+1) ∧
    (step (some ⟨some s.raw,s.auto,rev⟩) (some s)).2.notice = none := by
  let prior := {s.raw with literal := some oldKey}
  have ne : prior ≠ s.raw := by
    intro eq
    exact changed (Option.some.inj ((congrArg Raw.literal eq).trans new))
  change (step (some ⟨some prior,s.auto,rev⟩) (some s)).2.notice = _ ∧ _
  rw [changed_fingerprint_is_observable s prior rev ne room,unchanged_fingerprint_no_notice]
  trivial

end HarnessSecurity.SettingsView
