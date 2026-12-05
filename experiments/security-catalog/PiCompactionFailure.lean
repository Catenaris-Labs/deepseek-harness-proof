import PiCheckpointEvent
import PiFailureData
import «PiCompactionFailureProgram.types»

namespace HarnessSecurity.PiCompactionFailure
open Lean PiSessionWrite PiCheckpointEvent PiFailureData

inductive Cut | beforeWrite | writeThrew | afterWrite deriving DecidableEq, BEq, Repr

structure Position where
  started : Bool
  cut : Cut
  deriving DecidableEq, BEq, Repr

/-- Stop at the first failing operation. The append is committed in memory
    only when it returns. The start marker denotes entry into the reported run. -/
def locate (atStage : Stage) (started appended : Bool) : List Stage → Option Position
  | [] => none
  | s :: rest =>
    if s = atStage then some ⟨started,if appended then .afterWrite else if s = .append then .writeThrew else .beforeWrite⟩
    else locate atStage (started || s == .start) (appended || s == .append) rest

def position (route : Route) (stage : Stage) :=
  if stage = .start then none else locate stage false false (match route with | .manual => manualPath | _ => autoPath)

inductive FileEvidence | unknown | known (rows : Option (List Json)) deriving BEq

structure Effect where
  session : Session
  file : FileEvidence

/-- The file field describes available evidence about the complete file.
    A throwing filesystem call leaves its byte-level outcome unspecified. -/
def effect (s : Store) (e : Json) (c : Cut) : Effect :=
  let w := plan true true s.session e
  match c with
  | .beforeWrite => ⟨s.session,.known s.disk⟩
  | .writeThrew => ⟨reverted s.session e,.unknown⟩
  | .afterWrite => ⟨memory s.session e w,.known (written s.disk s.session e w)⟩

structure Diagnostic where
  signal : Bool
  cancelledByExtension : Bool
  fromExtension : Bool
  failedHandler : Bool
  message : String

def receipts (route : Route) (started : Bool) (d : Diagnostic) : List Json := Id.run do
  let (endEvent,notice) := match route with
    | .manual =>
      let aborted := Pure.cfManual d.signal d.cancelledByExtension
      let msg := if aborted then none else some (manualMessage d.message)
      (manualEnd aborted msg,manualNotice aborted msg d.fromExtension)
    | .threshold _ | .overflow _ =>
      let overflow := match route with | .overflow _ => true | _ => false
      let reason := if overflow then "overflow" else "threshold"
      let aborted := Pure.cfAuto d.signal d.cancelledByExtension
      let msg := if aborted then none else some (autoMessage overflow d.message)
      (autoEnd reason aborted msg,autoNotice reason aborted msg d.fromExtension)
  if !started then return []
  return endEvent :: (if d.failedHandler then [notice] else [])

def failure (route : Route) (stage : Stage) (d : Diagnostic) (s : Store) (row : Json) := do
  let p ← position route stage
  return (effect s row p.cut,receipts route p.started d)

/-- A returned append precedes exactly these three operations in the modelled
    segment, on either of the pinned caller paths. -/
theorem returned_append_iff (route : Route) (stage : Stage) :
    (position route stage).any (fun p => p.cut == .afterWrite) = true ↔
      stage = .snapshot ∨ stage = .refresh ∨ stage = .estimate := by
  cases route <;> cases stage <;> decide +revert

theorem preparation_status (d : Diagnostic) (retry : Bool) :
    (position .manual .prepare).map (fun p => receipts .manual p.started d) = some (receipts .manual true d) ∧
    (position (.threshold retry) .prepare).map (fun p => receipts (.threshold retry) p.started d) = some [] ∧
    (position (.overflow retry) .prepare).map (fun p => receipts (.overflow retry) p.started d) = some [] := by
  exact ⟨rfl,rfl,rfl⟩

theorem before_append_untouched (s : Store) (row : Json) :
    (effect s row .beforeWrite).session = s.session ∧
    (effect s row .beforeWrite).file = .known s.disk := ⟨rfl,rfl⟩

theorem write_error_evidence (s : Store) (row : Json) (fresh : s.session.index (Fork.txt row "id") = none) :
    (effect s row .writeThrew).session = s.session ∧ (effect s row .writeThrew).file = .unknown := by
  have h := failure_restores s.session row .append (by decide) fresh
  exact ⟨congrArg Prod.fst h,rfl⟩

/-- Identical failure receipts can accompany different complete files. The two
    runs stop on opposite sides of a successful append, with no partial write
    assumption in either case. The file was already aligned with flushed memory. -/
theorem same_failure_different_files (route : Route) (d : Diagnostic) (s : Store) (row : Json)
    (aligned : consistent s) (flushed : s.session.flushed = true) :
    let a := failure route .generate d s row
    let b := failure route .refresh d s row
    a.map Prod.snd = b.map Prod.snd ∧
    a.map (fun x => x.1.file) = some (.known (some s.session.rows)) ∧
    b.map (fun x => x.1.file) = some (.known (some (s.session.rows ++ [row]))) ∧
    a.map (fun x => x.1.file) ≠ b.map (fun x => x.1.file) := by
  have old := aligned flushed
  have diff : s.session.rows ≠ s.session.rows ++ [row] := by
    intro eq
    have len := congrArg List.length eq
    simp at len
  have early : position route .generate = some ⟨true,.beforeWrite⟩ := by cases route <;> rfl
  have late : position route .refresh = some ⟨true,.afterWrite⟩ := by cases route <;> rfl
  simp [failure,early,late,effect,plan,Pure.sessionSkipFile,written,flushed,old,diff]

/-- No decision procedure on the serialized failure events can recover
    whether the append returned on every run, even with the route fixed. -/
theorem failure_events_insufficient (route : Route) (d : Diagnostic) :
    ¬ ∃ judge : List Json → Bool, ∀ stage p, position route stage = some p →
      judge (receipts route p.started d) = (p.cut == .afterWrite) := by
  rintro ⟨judge,correct⟩
  have early : position route .generate = some ⟨true,.beforeWrite⟩ := by cases route <;> rfl
  have late : position route .refresh = some ⟨true,.afterWrite⟩ := by cases route <;> rfl
  have no : judge (receipts route true d) = false := correct _ _ early
  have yes : judge (receipts route true d) = true := correct _ _ late
  simp [no] at yes

/-- The row surviving a post-append failure is the checkpoint reconstructed
    from the actual selected leaf after the preceding successful writes. -/
theorem failed_after_checkpoint (s : Store) (xs : List Json) (aligned : consistent s)
    (flushed : (xs.foldl advance s).session.flushed = true) (millis : String → Json) (rank : String → Nat)
    (earlier : ∀ k e p, (xs.foldl advance s).session.index k = some e → Fork.txt e "parentId" ≠ "" →
      (xs.foldl advance s).session.index (Fork.txt e "parentId") = some p → rank (Fork.txt e "parentId") < rank k)
    (leaf : String) (selected : (xs.foldl advance s).session.leaf = some leaf) (nonempty : leaf ≠ "")
    (parent : Json) (found : (xs.foldl advance s).session.index leaf = some parent)
    (route : Route) (stage : Stage) (late : stage = .snapshot ∨ stage = .refresh ∨ stage = .estimate)
    (d : Diagnostic) (id stamp : String) (x : Summary) :
    let prior := xs.foldl advance s
    ∃ row, fromLeaf millis (rank leaf) prior.session id stamp x.text (some x.kept) x.tokensBefore
        x.details x.usage (some (toJson d.fromExtension)) = some row ∧
      (failure route stage d prior row).map (fun (e,events) => (e.file,e.session.index (Fork.txt row "id"),events)) =
        some (.known (some (s.session.rows ++ xs ++ [row])),some row,receipts route true d) := by
  obtain ⟨row,built,disk,index⟩ := last_checkpoint_on_disk s xs aligned flushed millis rank earlier leaf selected
    nonempty parent found id stamp x.text (some x.kept) x.tokensBefore x.details x.usage (some (toJson d.fromExtension))
  have pos : position route stage = some ⟨true,.afterWrite⟩ := by
    rcases late with rfl | rfl | rfl <;> cases route <;> rfl
  refine ⟨row,built,?_⟩
  simp only [failure,pos,Option.pure_def,Option.map]
  change some (FileEvidence.known (advance (xs.foldl advance s) row).disk,
    (advance (xs.foldl advance s) row).session.index (Fork.txt row "id"),_) = _
  rw [disk,index]

theorem aborted_diagnostic_private (route : Route) (d : Diagnostic) (a b : String)
    (cancelled : d.signal = true ∨ d.cancelledByExtension = true) :
    receipts route true {d with message := a} = receipts route true {d with message := b} := by
  rcases cancelled with h | h <;> cases route <;> simp [receipts,Pure.cfManual,Pure.cfAuto,h]

end HarnessSecurity.PiCompactionFailure
