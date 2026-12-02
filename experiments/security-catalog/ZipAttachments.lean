import ZipExport
import Lean.Data.Json

namespace HarnessSecurity.ZipAttachments
open Lean ZipExport

inductive Kind | image | file deriving DecidableEq, Repr
structure Ref where
  kind : Kind
  value : Json

private def field (v : Json) (k : String) := (v.getObjVal? k).toOption.getD .null
private def tag (v : Json) := ((field v "type").getStr?).toOption.getD ""
private def items (v : Json) := (v.getArr?.toOption.getD #[]).toList

private def block (v : Json) : Option Ref := do
  let kind ← match tag v with
    | "image" => some Kind.image
    | "file" => some Kind.file
    | _ => none
  let ref := field v "attachment"
  match ref with
  | .arr _ | .obj _ => some ⟨kind,ref⟩
  | _ => none

private def content (v : Json) := (items v).filterMap block

private def completed (data : Json) : List Ref :=
  (items (field data "stream")).filterMap fun record => do
    let chunk := field record "chunk"
    if Pure.zipCompletedBlock (tag record) (tag chunk) then block (field chunk "block") else none

/-- Input is a parsed JSONL row. The store's successful extraction path uses
arrays of records for a present assistant stream. -/
def eventRefs (event : Json) : List Ref :=
  let data := field event "data"
  let message := field (field data "message") "content"
  match Pure.zipCarrier (tag event) with
  | "content" => content (field data "content")
  | "message" => content message
  | "inserted" => (items (field data "inserted")).flatMap fun m => content (field m "content")
  | "summary" => content (field data "summary") ++ content (field data "rawOutput")
  | "message-stream" => content message ++ completed data
  | "stream" => completed data
  | _ => []

/-- coerce is JavaScript String on the field value, with none for undefined.
The file map's literal NUL separator is part of the key. -/
def key (coerce : Option Json → String) (r : Ref) : Kind × String :=
  let id := coerce (r.value.getObjVal? "attachmentId").toOption
  (r.kind,match r.kind with
    | .image => id
    | .file => id ++ String.singleton (Char.ofNat 0) ++ coerce (r.value.getObjVal? "name").toOption)

private def put (coerce : Option Json → String) (r : Ref) : List Ref → List Ref
  | [] => [r]
  | x::xs => if key coerce x = key coerce r then r::xs else x::put coerce r xs

private def merge (coerce : Option Json → String) (out rs : List Ref) :=
  rs.foldl (fun acc r => put coerce r acc) out

def references (coerce : Option Json → String) (logs : List (List Json)) :=
  let all := logs.foldl (fun acc events =>
    merge coerce acc (merge coerce [] (events.flatMap eventRefs))) []
  all.filter (·.kind == .image) ++ all.filter (·.kind == .file)

private theorem put_from (c : Option Json → String) (r x : Ref) (old : List Ref)
    (h : x ∈ put c r old) : x = r ∨ x ∈ old := by
  induction old with
  | nil => simpa [put] using h
  | cons y ys ih =>
    by_cases e : key c y = key c r
    · simp [put,e] at h ⊢; tauto
    · simp [put,e] at h ⊢
      rcases h with eq | later
      · tauto
      · rcases ih later with eq|prev <;> tauto

private theorem merge_from (c : Option Json → String) (rs old : List Ref) (x : Ref)
    (h : x ∈ merge c old rs) : x ∈ old ∨ x ∈ rs := by
  induction rs generalizing old with
  | nil => simpa [merge] using h
  | cons r rs ih =>
    rcases ih (put c r old) h with added|later
    · rcases put_from _ _ _ _ added with eq|prev <;> simp_all
    · simp [later]

private theorem fold_from (c : Option Json → String) (logs : List (List Json)) (old : List Ref) (x : Ref)
    (h : x ∈ logs.foldl (fun acc events => merge c acc (merge c [] (events.flatMap eventRefs))) old) :
    x ∈ old ∨ ∃ es ∈ logs, ∃ e ∈ es, x ∈ eventRefs e := by
  induction logs generalizing old with
  | nil => simpa using h
  | cons es logs ih =>
    rcases ih _ h with now | later
    · rcases merge_from _ _ _ _ now with prev|src
      · exact Or.inl prev
      · have raw := merge_from _ _ _ _ src
        simp only [List.not_mem_nil,false_or,List.mem_flatMap] at raw
        exact Or.inr ⟨es,by simp,raw⟩
    · obtain ⟨es',hes,e,he,hr⟩ := later
      exact Or.inr ⟨es',List.mem_cons_of_mem _ hes,e,he,hr⟩

theorem store_request_provenance (c : Option Json → String) (logs : List (List Json)) (x : Ref)
    (h : x ∈ references c logs) : ∃ es ∈ logs, ∃ e ∈ es, x ∈ eventRefs e := by
  unfold references at h
  rcases List.mem_append.mp h with img|file
  · simpa using fold_from c logs [] x (List.mem_of_mem_filter img)
  · simpa using fold_from c logs [] x (List.mem_of_mem_filter file)

inductive ObjectRead (α : Type)
  | payload (data : α)
  | omitted (message : String)
  | failed
  deriving DecidableEq, Repr

structure Objects (α : Type) where
  files : List (String × α)
  missingLines : List String
  failed : Bool
  reads : List Ref

/-- Logical entry boundary. A nonrecoverable failure stops generation. The
caller emits the missing-attachments file only on normal completion. -/
def objects (path : Ref → String) (get : Ref → ObjectRead α) : List Ref → Objects α
  | [] => ⟨[],[],false,[]⟩
  | r::rs =>
    match get r with
    | .failed => ⟨[],[],true,[r]⟩
    | .payload bytes =>
      let later := objects path get rs
      { later with files := (path r,bytes)::later.files, reads := r::later.reads }
    | .omitted msg =>
      let later := objects path get rs
      { later with missingLines := (path r ++ "\t" ++ msg)::later.missingLines, reads := r::later.reads }

private theorem objects_agree (p : Ref → String) (s t : Ref → ObjectRead α) (refs : List Ref)
    (h : ∀ r ∈ refs, s r = t r) : objects p s refs = objects p t refs := by
  induction refs with
  | nil => rfl
  | cons r rs ih =>
    have later := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [objects,h r (by simp),later]

theorem unreferenced_objects_private (c : Option Json → String) (p : Ref → String)
    (logs : List (List Json)) (s t : Ref → ObjectRead α)
    (agree : ∀ es ∈ logs, ∀ e ∈ es, ∀ r ∈ eventRefs e, s r = t r) :
    objects p s (references c logs) = objects p t (references c logs) := by
  apply objects_agree
  intro r hr
  obtain ⟨es,hes,e,he,ref⟩ := store_request_provenance _ _ _ hr
  exact agree es hes e he r ref

def missingManifest (out : Objects α) : Option String :=
  if out.failed || out.missingLines.isEmpty then none else
    some (String.intercalate "\n" out.missingLines ++ "\n")

private theorem log_origin (s : String → Observation String) (plan : List String) (k text : String)
    (h : (k,text) ∈ (readLogs s plan).entries) : k ∈ plan ∧ s k = .found text := by
  induction plan with
  | nil => simp [readLogs] at h
  | cons x xs ih =>
    cases e : s x with
    | found v =>
      simp only [readLogs,e,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|tail
      · exact ⟨by simp,e⟩
      · obtain ⟨hk,read⟩ := ih tail
        exact ⟨List.mem_cons_of_mem _ hk,read⟩
    | missing => simp [readLogs,e] at h
    | failed => simp [readLogs,e] at h

/-- The successful lineage observation (when requested) and the root select
the logs. Each acquired log contributes its own JSONL events before any
attachment is read. Inputs represent actual per-ID reads; compression and
HTTP transport operate downstream of these logical entries. -/
def archive (o : Order) (rows : List Row) (root : String) (desc : Bool)
    (s : String → Observation String) (decode : String → List Json)
    (c : Option Json → String) (p : Ref → String) (get : Ref → ObjectRead α) :=
  let log := readLogs s (if desc then walk o rows [] [root] else [root])
  let refs := references c (log.entries.map (fun r => decode r.2))
  (log, if log.stopped then none else some (objects p get refs))

theorem archive_noninterference (o : Order) (l r : List Row) (root : String) (desc : Bool)
    (s t : String → Observation String) (decode : String → List Json)
    (c : Option Json → String) (p : Ref → String) (a b : Ref → ObjectRead α)
    (within : String → Prop) (initial : within root) (closed : Closed within l)
    (index : ∀ k, within k → children o l k = children o r k)
    (data : ∀ k, within k → s k = t k)
    (stored : ∀ k, within k → ∀ text, s k = .found text → ∀ e ∈ decode text,
      ∀ ref ∈ eventRefs e, a ref = b ref) :
    archive o l root desc s decode c p a = archive o r root desc t decode c p b := by
  let plan := if desc then walk o l [] [root] else [root]
  have start : ∀ k ∈ [root], within k := by simpa using initial
  have contained : ∀ k ∈ plan, within k := by
    dsimp [plan]
    cases desc
    · exact start
    · exact walk_stays_inside _ _ _ _ within closed start
  have logs := log_export_noninterference o l r root desc s t within initial closed index data
  unfold archive
  rw [← logs]
  have agree := unreferenced_objects_private c p ((readLogs s plan).entries.map (fun r => decode r.2)) a b
  have same := agree (by
    intro es hes e he ref href
    obtain ⟨⟨k,text⟩,hk,rfl⟩ := List.mem_map.mp hes
    obtain ⟨inPlan,src⟩ := log_origin s plan k text hk
    exact stored k (contained k inPlan) text src e he ref href)
  exact congrArg (fun obs => (readLogs s plan, if (readLogs s plan).stopped then none else some obs)) same

/-- The default mode does not consult lineage. Both stores may even
disagree about all parent IDs and the existence of every other session. -/
theorem root_only_archive_private (o : Order) (l r : List Row) (root : String)
    (s t : String → Observation String) (decode : String → List Json)
    (c : Option Json → String) (p : Ref → String) (a b : Ref → ObjectRead α)
    (same : s root = t root) (stored : ∀ text, s root = .found text →
      ∀ e ∈ decode text, ∀ ref ∈ eventRefs e, a ref = b ref) :
    archive o l root false s decode c p a = archive o r root false t decode c p b := by
  apply archive_noninterference o [] [] root false s t decode c p a b (· = root) rfl
  · intro row mem; simp at mem
  · intro _ _; rfl
  · intro k eq; exact eq ▸ same
  · intro k eq; exact eq ▸ stored

end HarnessSecurity.ZipAttachments
