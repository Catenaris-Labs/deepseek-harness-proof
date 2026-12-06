import CredentialListSource
import CredentialRecordFile
import ProjectionBodies

namespace HarnessSecurity.CredentialList

open CredentialListIR
open Projection

def checkedKey (key : String) : Except String String :=
  match CredentialRecordFile.address key with
  | .ok () => .ok key
  | .error e => .error (e.name ++ ": " ++ e.message)

/-- Keep the public inputs of the two executions fixed: source and order of
    entries, keys, tags, errors of the loader and reads of the abort signal. -/
theorem private_fields (host : Host) (left right : HiddenFields) (guards : List (Option String)) :
    piReadOnly.observe host left guards = piReadOnly.observe host right guards ∧
    piStored.observe host left guards = piStored.observe host right guards ∧
    dshLocal.observe host left guards = dshLocal.observe host right guards :=
  ⟨rfl, rfl, rfl⟩

def piRows (rows : Rows) : Output := rows.map fun (key, tag) => [("providerId", key), ("type", tag)]
def localRows (rows : Rows) : Output := rows.map fun (key, tag) => [("key", key), ("kind", tag)]

private theorem rows_ok (build : α → Except String β) (result : α → β) (rows : List α)
    (ok : ∀ r ∈ rows, build r = .ok (result r)) :
    rows.mapM build = .ok (rows.map result) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.mapM_cons, ok r (by simp), ih (fun x hx => ok x (by simp [hx]))]
    rfl

private theorem pi_fields (h : Host) (f : HiddenFields) (src : Source)
    (tag : src.tagField = "type") (rows : Rows) :
    projectRows h f src rows [("providerId", .key), ("type", .property "type")] = .ok (piRows rows) := by
  apply rows_ok
  intro r _
  simp [column, tag]
  rfl

private theorem local_fields (h : Host) (f : HiddenFields) (rows : Rows)
    (valid : ∀ r ∈ rows, h.parseKey r.1 = .ok r.1) :
    projectRows h f .localMap rows [("key", .parsedKey), ("kind", .property "kind")] = .ok (localRows rows) := by
  apply rows_ok
  intro r hr
  simp [column, valid r hr, Source.tagField]
  rfl

theorem pi_results (h : Host) (f : HiddenFields) (rows : Rows)
    (load : h.read .piLoad = .ok rows) (latest : h.read .piLatest = .ok rows) :
    (piReadOnly.observe h f []).outcome = .fulfilled (piRows rows) ∧
    (piStored.observe h f []).outcome = .fulfilled (piRows rows) := by
  cases signal : h.hasSignal <;>
    simp [Method.observe, piReadOnly, piStored, run, signal, load, latest, pi_fields h f .piLoad rfl, pi_fields h f .piLatest rfl, emit]

theorem dsh_result (h : Host) (f : HiddenFields) (rows : Rows) (load : h.read .localMap = .ok rows)
    (valid : ∀ r ∈ rows, h.parseKey r.1 = .ok r.1) (guards : List (Option String)) :
    dshLocal.observe h f guards = ⟨[.read .localMap, .resolve], .fulfilled (localRows rows)⟩ := by
  simp [Method.observe, dshLocal, run, load, local_fields h f rows valid, emit]

private theorem mapM_members (build : α → Except ε β) (xs : List α) (ys : List β) (ok : xs.mapM build = .ok ys)
    (property : β → Prop) (kept : ∀ x y, build x = .ok y → property y) : ∀ y ∈ ys, property y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases row : build x with
    | error e => rw [row] at ok; cases ok
    | ok y =>
      rw [row] at ok
      cases tail : xs.mapM build with
      | error e => rw [tail] at ok; cases ok
      | ok rest =>
        rw [tail] at ok
        cases ok
        exact List.forall_mem_cons.mpr ⟨kept x y row, ih rest tail⟩

/-- A successful parse of the DSH store discharges the key-validity premise
    for every row, including stores with no records. -/
theorem parsed_keys (heap : CredentialRecordFile.Heap n) (quote : CredentialRecordFile.Val n → String)
    (file : String) (raw : CredentialRecordFile.Val n) (store : CredentialRecordFile.Store n)
    (ok : CredentialRecordFile.parse heap quote file raw = .ok store) :
    ∀ row ∈ store, checkedKey row.1 = .ok row.1 := by
  unfold CredentialRecordFile.parse at ok
  split at ok
  · cases ok; simp
  · split at ok
    · apply mapM_members _ _ store ok
      intro ⟨key, value⟩ output success
      cases addr : CredentialRecordFile.address key with
      | error err => simp only [addr] at success; cases success
      | ok accepted =>
        cases accepted
        cases parsed : CredentialRecordFile.parseOne heap quote file key value with
        | error err => simp only [addr, parsed] at success; cases success
        | ok stored =>
          simp only [addr, parsed] at success
          cases success
          simp [checkedKey, addr]
    · cases ok

theorem dsh_parsed_store (h : Host) (f : HiddenFields) (guards : List (Option String))
    (heap : CredentialRecordFile.Heap n) (quote : CredentialRecordFile.Val n → String)
    (file : String) (raw : CredentialRecordFile.Val n) (store : CredentialRecordFile.Store n)
    (ok : CredentialRecordFile.parse heap quote file raw = .ok store)
    (load : h.read .localMap = .ok (CredentialRecordFile.listed store)) (parser : h.parseKey = checkedKey) :
    dshLocal.observe h f guards =
      ⟨[.read .localMap, .resolve], .fulfilled (localRows (CredentialRecordFile.listed store))⟩ := by
  apply dsh_result h f _ load _ guards
  intro row member
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  rw [parser]
  exact parsed_keys heap quote file raw store ok a ha

theorem dsh_invalid_first (h : Host) (f : HiddenFields) (key tag message : String)
    (rest : Rows) (guards : List (Option String)) (load : h.read .localMap = .ok ((key, tag) :: rest))
    (invalid : h.parseKey key = .error message) :
    dshLocal.observe h f guards = ⟨[.read .localMap], .threw message⟩ := by
  simp [Method.observe, dshLocal, run, load, projectRows, List.mapM_cons, column, invalid, failed, emit]
  exact ⟨rfl, rfl⟩

theorem pi_abort_order (h : Host) (f : HiddenFields) (rows : Rows) (message : String)
    (signal : h.hasSignal = true) (load : h.read .piLoad = .ok rows) (latest : h.read .piLatest = .ok rows) :
    piReadOnly.observe h f [some message] = ⟨[.guardSignal], .rejected message⟩ ∧
    piReadOnly.observe h f [none, some message] = ⟨[.guardSignal, .read .piLoad, .guardSignal], .rejected message⟩ ∧
    piStored.observe h f [some message] = ⟨[.read .piLatest, .guardSignal], .rejected message⟩ := by
  simp [Method.observe, piReadOnly, piStored, run, signal, load, latest, pi_fields h f .piLoad rfl, emit, failed]

/-- Keep the exact ordered field values observed by the prior per-row proofs. -/
theorem projected_values (rows : Rows) (secret : String → String) :
    (piRows rows).map (List.map Prod.snd) =
      rows.map (fun (k,t) => (ProjectedBodies.piReadOnlyInfo (.value k) (.value t) (.value (secret k))).eval.toList) ∧
    (piRows rows).map (List.map Prod.snd) =
      rows.map (fun (k,t) => (ProjectedBodies.piStoredInfo (.value k) (.value t) (.value (secret k))).eval.toList) ∧
    (localRows rows).map (List.map Prod.snd) =
      rows.map (fun (k,t) => (ProjectedBodies.dshRecordInfo (.value k) (.value t) (.value (secret k))).eval.toList) := by
  simp only [piRows, localRows, List.map_map]
  exact ⟨rfl,rfl,rfl⟩

end HarnessSecurity.CredentialList
