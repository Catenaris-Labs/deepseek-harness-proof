import PiTranscript
import PiInvocation
import PiDiskRecovery
import «PiRestoreToolProgram.types»

namespace HarnessSecurity.PiRestoreTools
open Lean PiInvocation PiBody

/-- Restore consumes tool names, never the definition object in the transcript.
    Keep just the two name arrays needed by the existing transcript replay. -/
def systemDelta (row : Json) : Option Value :=
  let message := Fork.val row "message"
  let names := fun field => Value.arr ((Fork.arr (Fork.val message field)).map fun t =>
    Value.obj [("name",.str (Fork.txt t "name"))])
  if Pure.prtSystem (Fork.kind row) (Fork.txt message "role") then
    some (.obj [("role",.str "system"),("toolsAdded",names "toolsAdded"),("toolsRemoved",names "toolsRemoved")])
  else none

def editName : PiTranscript.Edit → String
  | .add t => PiTranscript.name t
  | .remove k => k

def mentioned (messages : List Value) :=
  (messages.flatMap PiTranscript.edits).map editName

def recorded (messages : List Value) :=
  (PiTranscript.replay messages).map Prod.fst

def modify (names : List String) (entry : String) : List String :=
  match entry.toList with
  | '+' :: tail =>
    let key := String.ofList tail
    if key.isEmpty || names.contains key then names else names ++ [key]
  | '-' :: tail => names.erase (String.ofList tail)
  | _ => names

structure Policy where
  cfg : Config
  definitions : List Tool
  builtin : String → Bool
  registrationActive : String → Bool

def additions (p : Policy) (messages : List Value) :=
  ((values p.cfg p.definitions).map Tool.name).filter fun k =>
    Pure.prtNew ((mentioned messages).contains k) (p.builtin k) (p.registrationActive k)

def requested (p : Policy) (messages : List Value) (modifiers : List String) :=
  modifiers.foldl modify (recorded messages ++ additions p messages)

structure State where
  active : List Tool
  pending : List String
  restored : List String

def fromSystem (p : Policy) (old : List Tool) (mods : List String) (messages : List Value) : State :=
  if messages.isEmpty then ⟨old,[],[]⟩ else
    let names := requested p messages mods
    let active := loadout p.cfg (registry p.cfg p.definitions) (old.map Tool.name) names
    let live := active.map Tool.name
    ⟨active,(names.filter (allowed p.cfg)).eraseDups.filter (fun k => !live.contains k),
      (mods.foldl modify (recorded messages)).eraseDups⟩

def restore (p : Policy) (old : List Tool) (mods : List String) (rows : List Json) :=
  fromSystem p old mods (rows.filterMap systemDelta)

/-- At startup the SDK decides whether to consult transcript declarations.
    A plain explicit tool list and --no-tools both suppress this restore. -/
def startup (p : Policy) (old : List Tool) (tools : Option (List String)) (disabled : Bool) (rows : List Json) :=
  let names := tools.getD []
  let hasModifiers := names.any fun s => s.startsWith "+" || s.startsWith "-"
  if Pure.prtRestoreOnStart tools.isNone hasModifiers disabled then restore p old names rows else ⟨old,[],[]⟩

theorem default_start_replays (p : Policy) (old : List Tool) (rows : List Json) :
    startup p old none false rows = restore p old [] rows := rfl

theorem disabled_start_keeps_config (p : Policy) (old : List Tool) (tools : Option (List String)) (rows : List Json) :
    startup p old tools true rows = ⟨old,[],[]⟩ := by simp [startup,Pure.prtRestoreOnStart]

theorem plain_tool_list_keeps_config (p : Policy) (old : List Tool) (names : List String) (rows : List Json)
    (plain : names.any (fun s => s.startsWith "+" || s.startsWith "-") = false) :
    startup p old (some names) false rows = ⟨old,[],[]⟩ := by
  simp [startup,Pure.prtRestoreOnStart,plain]

def fromLeaf (p : Policy) (old : List Tool) (mods : List String) (idx : PiBranchFile.Index)
    (fuel : Nat) (leaf : String) :=
  (PiBranchFile.walk idx fuel leaf).map fun backward => restore p old mods backward.reverse

def fromOpened (p : Policy) (old : List Tool) (mods : List String) (disk : PiDiskRecovery.Opened) (fuel : Nat) :=
  let last := (PiDiskRecovery.activeRows disk.rows).getLast?
  fromLeaf p old mods (disk.rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel
    (last.elim "" (fun e => Fork.txt e "id"))

def diskLoadout (p : Policy) (old : List Tool) (mods : List String) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) (fuel : Nat) := do
  let disk ← PiDiskRecovery.openRead present nonempty fresh uuid
    (PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine parts))
  fromOpened p old mods disk fuel

theorem chunk_independent (p : Policy) (old : List Tool) (mods : List String) (a b : List (List Char))
    (sameFile : a.flatten = b.flatten) (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) (fuel : Nat) :
    diskLoadout p old mods a present nonempty fresh uuid fuel = diskLoadout p old mods b present nonempty fresh uuid fuel := by
  simp only [diskLoadout,PiDiskRecovery.chunks,PiDiskRecovery.chunk_boundaries,sameFile]

theorem outside_branch (p : Policy) (old : List Tool) (mods : List String) (left right : PiBranchFile.Index)
    (scope : String → Prop) (agree : ∀ k, scope k → left k = right k)
    (closed : ∀ k row, scope k → left k = some row → scope (Fork.txt row "parentId") ∨ Fork.txt row "parentId" = "")
    (fuel : Nat) (leaf : String) (inside : scope leaf ∨ leaf = "") :
    fromLeaf p old mods left fuel leaf = fromLeaf p old mods right fuel leaf := by
  unfold fromLeaf
  rw [PiBranchFile.path_local left right scope agree closed fuel leaf inside]

theorem ordinary_row_no_authority (p : Policy) (old : List Tool) (mods : List String)
    (before after : List Json) (row : Json)
    (ordinary : Fork.kind row ≠ "message" ∨ Fork.txt (Fork.val row "message") "role" ≠ "system") :
    restore p old mods (before ++ row :: after) = restore p old mods (before ++ after) := by
  have ignored : systemDelta row = none := by
    rcases ordinary with h | h <;> simp [systemDelta,Pure.prtSystem,h]
  simp [restore,ignored]

theorem no_system_keeps_loadout (p : Policy) (old : List Tool) (mods : List String) (rows : List Json)
    (empty : rows.filterMap systemDelta = []) :
    restore p old mods rows = ⟨old,[],[]⟩ := by simp [restore,empty,fromSystem]

theorem pending_requires_admission (p : Policy) (old : List Tool) (mods : List String) (rows : List Json)
    (key : String) (pending : key ∈ (restore p old mods rows).pending) :
    allowed p.cfg key = true ∧ key ∈ requested p (rows.filterMap systemDelta) mods ∧
      key ∉ (restore p old mods rows).active.map Tool.name := by
  unfold restore fromSystem at *
  split at pending
  · contradiction
  · rename_i system
    simp [system] at pending ⊢
    tauto

private theorem modified_source (base mods : List String) (key : String)
    (member : key ∈ mods.foldl modify base) : key ∈ base ∨ "+" ++ key ∈ mods := by
  induction mods generalizing base with
  | nil => exact Or.inl member
  | cons entry rest ih =>
    rcases ih (modify base entry) member with here | later
    · cases chars : entry.toList with
      | nil => exact Or.inl (by simpa [modify,chars] using here)
      | cons first tail =>
        by_cases plus : first = '+'
        · subst first
          by_cases unchanged : tail = [] ∨ String.ofList tail ∈ base
          · exact Or.inl (by simpa [modify,chars,unchanged] using here)
          · simp [modify,chars,unchanged] at here
            rcases here with old | rfl
            · exact Or.inl old
            · have eq := congrArg String.ofList chars
              exact Or.inr (List.mem_cons.mpr (Or.inl (by simpa using eq.symm)))
        · by_cases minus : first = '-'
          · subst first
            exact Or.inl (List.mem_of_mem_erase (by simpa [modify,chars] using here))
          · exact Or.inl (by simpa [modify,chars,plus,minus] using here)
    · exact Or.inr (List.mem_cons_of_mem _ later)

/-- When the transcript supplied a loadout, any entry into a model-selected
    tool reaches a current registry definition. Its name has a source in
    the replay, the newly registered tools rule, or an explicit addition. -/
theorem restored_execution_authority (p : Policy) (old : List Tool) (mods : List String) (rows : List Json)
    (hasSystem : (rows.filterMap systemDelta).isEmpty = false)
    (route : PermissionEntry.PiRoute) (call : Call) (gates : Gates) (codec : Codec) (context : Bool) (e : PiInvocation.Entry)
    (executed : enter route (restore p old mods rows).active call gates codec context = some e) :
    let messages := rows.filterMap systemDelta
    registry p.cfg p.definitions call.name = some e.tool ∧
      canActivate p.cfg (registry p.cfg p.definitions) call.name = true ∧
      (call.name ∈ recorded messages ∨
        (call.name ∉ mentioned messages ∧ p.builtin call.name = false ∧ p.registrationActive call.name = true) ∨
        "+" ++ call.name ∈ mods) := by
  simp only [restore,fromSystem,hasSystem,Bool.false_eq_true,ite_false] at executed
  obtain ⟨req,active,hit⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ executed
  refine ⟨hit,active,?_⟩
  rcases modified_source _ mods call.name req with base | explicit
  · rcases List.mem_append.mp base with recordedName | extra
    · exact Or.inl recordedName
    · have newTool := (List.mem_filter.mp extra).2
      exact Or.inr (Or.inl (by simpa [Pure.prtNew] using newTool))
  · exact Or.inr (Or.inr explicit)

theorem disk_restore_branch (p : Policy) (old : List Tool) (mods : List String) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) (fuel : Nat) (state : State)
    (loaded : diskLoadout p old mods parts present nonempty fresh uuid fuel = some state) :
    ∃ disk back, PiDiskRecovery.openRead present nonempty fresh uuid
          (PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine parts)) = some disk ∧
      PiBranchFile.walk (disk.rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel
        ((PiDiskRecovery.activeRows disk.rows).getLast?.elim "" (fun r => Fork.txt r "id")) = some back ∧
      state = restore p old mods back.reverse := by
  unfold diskLoadout at loaded
  cases diskRead : PiDiskRecovery.openRead present nonempty fresh uuid
      (PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine parts)) with
  | none => simp [diskRead] at loaded
  | some disk =>
    simp only [diskRead] at loaded
    unfold fromOpened fromLeaf at loaded
    cases walked : PiBranchFile.walk (disk.rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel
        ((PiDiskRecovery.activeRows disk.rows).getLast?.elim "" (fun r => Fork.txt r "id")) with
    | none => simp [walked] at loaded
    | some back =>
      simp [walked] at loaded
      subst state
      exact ⟨disk,back,rfl,walked,rfl⟩

/-- Trace an actual modeled entry back through file loading and the leaf's
    parent chain, including the case where restore kept the old loadout. -/
theorem disk_execution_source (p : Policy) (old : List Tool) (mods : List String) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) (fuel : Nat) (state : State)
    (loaded : diskLoadout p old mods parts present nonempty fresh uuid fuel = some state)
    (route : PermissionEntry.PiRoute) (call : Call) (gates : Gates) (codec : Codec) (context : Bool) (e : PiInvocation.Entry)
    (executed : enter route state.active call gates codec context = some e) :
    ∃ disk back, PiDiskRecovery.openRead present nonempty fresh uuid
          (PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine parts)) = some disk ∧
      PiBranchFile.walk (disk.rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel
        ((PiDiskRecovery.activeRows disk.rows).getLast?.elim "" (fun r => Fork.txt r "id")) = some back ∧
      let messages := back.reverse.filterMap systemDelta
      (messages = [] ∧ state.active = old) ∨
        (registry p.cfg p.definitions call.name = some e.tool ∧
         canActivate p.cfg (registry p.cfg p.definitions) call.name = true ∧
         (call.name ∈ recorded messages ∨
           (call.name ∉ mentioned messages ∧ p.builtin call.name = false ∧ p.registrationActive call.name = true) ∨
           "+" ++ call.name ∈ mods)) := by
  obtain ⟨disk,back,opened,walked,rfl⟩ := disk_restore_branch _ _ _ _ _ _ _ _ _ _ loaded
  refine ⟨disk,back,opened,walked,?_⟩
  by_cases empty : back.reverse.filterMap systemDelta = []
  · exact Or.inl ⟨empty,by simp [restore,fromSystem,empty]⟩
  · exact Or.inr (restored_execution_authority _ _ _ _ (by simpa using empty) _ _ _ _ _ _ executed)

private theorem key_missing (table : PiTranscript.Table) (key : String)
    (missing : PiTranscript.lookup key table = none) : key ∉ table.map Prod.fst := by
  induction table with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨k,v⟩
    by_cases h : k = key <;> simp_all [PiTranscript.lookup,eq_comm]

/-- A recorded removal survives restore even for a normally auto-activated
    extension. A later explicit +name is a separate source of authority. -/
theorem removed_tool_cannot_enter (p : Policy) (old : List Tool) (mods : List String) (rows : List Json)
    (hasSystem : (rows.filterMap systemDelta).isEmpty = false)
    (route : PermissionEntry.PiRoute) (call : Call) (gates : Gates) (codec : Codec) (context : Bool)
    (before after : List PiTranscript.Edit)
    (lastChange : (((rows.filterMap systemDelta).filter PiTranscript.isSystem).flatMap PiTranscript.edits) =
      before ++ [PiTranscript.Edit.remove call.name] ++ after)
    (unchanged : ∀ op ∈ after, ∀ old, PiTranscript.onName call.name old op = old)
    (noOverride : "+" ++ call.name ∉ mods) :
    enter route (restore p old mods rows).active call gates codec context = none := by
  have gone : PiTranscript.lookup call.name (PiTranscript.replay (rows.filterMap systemDelta)) = none := by
    unfold PiTranscript.replay
    rw [lastChange]
    exact PiTranscript.final_removal _ _ _ _ unchanged
  have removed : PiTranscript.Edit.remove call.name ∈
      (((rows.filterMap systemDelta).filter PiTranscript.isSystem).flatMap PiTranscript.edits) := by
    rw [lastChange]; simp
  obtain ⟨m,hm,op⟩ := List.mem_flatMap.mp removed
  have seen : call.name ∈ mentioned (rows.filterMap systemDelta) :=
    List.mem_map.mpr ⟨.remove call.name,List.mem_flatMap.mpr ⟨m,List.mem_of_mem_filter hm,op⟩,rfl⟩
  cases h : enter route (restore p old mods rows).active call gates codec context with
  | none => rfl
  | some e =>
    rcases (restored_execution_authority _ _ _ _ hasSystem _ _ _ _ _ _ h).2.2 with fromLog | fresh | flag
    · exact False.elim (key_missing _ _ gone fromLog)
    · exact False.elim (fresh.1 seen)
    · exact False.elim (noOverride flag)

end HarnessSecurity.PiRestoreTools
