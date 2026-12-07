import PtyModeSource

namespace HarnessSecurity.PtyMode
open PtyModeSource

structure Event where
  kind : String
  mode : String
  deriving DecidableEq, Repr

/-- Session and agent are object identities. The same public session name
    does not suffice to match the fence. Counts refer to this owner's set. -/
structure Fence where
  owner : Nat
  session : Nat
  pending : Nat
  recordOwners : List Nat
  fallback : String

def Fence.activity (f : Fence) := active f.pending f.recordOwners f.owner

theorem active_iff (f : Fence) : f.activity = true ↔ f.pending > 0 ∨ f.owner ∈ f.recordOwners := by
  simp [Fence.activity,active]

theorem veto_iff (f : Fence) (name : String) (subject : Nat) (e : Event) (folded : Option String) :
    veto name subject f.session e.kind e.mode folded f.fallback f.activity = true ↔
      name = "session/event" ∧ subject = f.session ∧ e.kind = "sandbox/mode" ∧
      e.mode ≠ folded.getD f.fallback ∧ (f.pending > 0 ∨ f.owner ∈ f.recordOwners) := by
  rw [← active_iff]
  by_cases channel : name = "session/event" <;> by_cases same : subject = f.session <;>
    by_cases mode : e.kind = "sandbox/mode" <;> by_cases unchanged : e.mode = folded.getD f.fallback <;>
    cases live : f.activity <;> simp [veto,channel,same,mode,unchanged]

/-- The sandbox-policy projection applies exactly sandbox/mode records. -/
def fold (prior : Option String) (entries : List Event) := entries.foldl
  (fun state e => if e.kind = "sandbox/mode" then some e.mode else state) prior

/-- Both publication forms collect the dispatch callbacks before the first log
    push. Attachment plus a live fence is the path on which Cordis checks veto.
    Other failures before the first push are represented by preCommitOK. -/
def publish (f : Fence) (attachedFence preCommitOK : Bool) (subject : Nat) (initial : Option String)
    (prior changes : List Event) : List Event :=
  let current := fold initial prior
  if preCommitOK && !(attachedFence && changes.any
      (fun e => veto "session/event" subject f.session e.kind e.mode current f.fallback f.activity)) then
    prior ++ changes else prior

theorem rejected_batch (f : Fence) (ready : Bool) (initial : Option String) (prior batch : List Event)
    (e : Event) (inBatch : e ∈ batch) (mode : e.kind = "sandbox/mode")
    (changed : e.mode ≠ (fold initial prior).getD f.fallback) (activeNow : f.activity = true) :
    publish f true ready f.session initial prior batch = prior := by
  have vetoed := (veto_iff f "session/event" f.session e (fold initial prior)).mpr
    ⟨rfl,rfl,mode,changed,(active_iff f).mp activeNow⟩
  have someVeto : batch.any (fun item => veto "session/event" f.session f.session item.kind item.mode
      (fold initial prior) f.fallback f.activity) = true := List.any_eq_true.mpr ⟨e,inBatch,vetoed⟩
  simp [publish,someVeto]

private theorem fold_same (fallback wanted : String) (rows : List Event)
    (preserves : ∀ e ∈ rows, e.kind = "sandbox/mode" → e.mode = wanted)
    (prior : Option String) (same : prior.getD fallback = wanted) :
    (fold prior rows).getD fallback = wanted := by
  induction rows generalizing prior with
  | nil => exact same
  | cons head rest ih =>
    apply ih (fun e mem => preserves e (List.mem_cons_of_mem head mem))
    by_cases mode : head.kind = "sandbox/mode"
    · simpa [mode] using preserves head (by simp) mode
    · simpa [mode] using same

theorem active_policy_stable (f : Fence) (ready : Bool) (initial : Option String)
    (prior batch : List Event) (activeNow : f.activity = true) :
    (fold initial (publish f true ready f.session initial prior batch)).getD f.fallback =
      (fold initial prior).getD f.fallback := by
  by_cases blocked : (batch.any (fun item => veto "session/event" f.session f.session item.kind item.mode
      (fold initial prior) f.fallback f.activity)) = true
  · simp [publish,blocked]
  ·
    have clean : ∀ e ∈ batch, veto "session/event" f.session f.session e.kind e.mode
        (fold initial prior) f.fallback f.activity = false := by simpa using blocked
    have unchanged (e : Event) (mem : e ∈ batch) (mode : e.kind = "sandbox/mode") :
        e.mode = (fold initial prior).getD f.fallback := by
      by_cases eq : e.mode = (fold initial prior).getD f.fallback
      · exact eq
      have rejected := (veto_iff f "session/event" f.session e _).mpr
        ⟨rfl,rfl,mode,eq,(active_iff f).mp activeNow⟩
      have noVeto := clean e mem
      simp [rejected] at noVeto
    cases ready with
    | false => simp [publish]
    | true =>
      have published : publish f true true f.session initial prior batch = prior ++ batch := by
        have noHit := Bool.eq_false_iff.mpr blocked
        simp only [publish, noHit, Bool.and_false, Bool.not_false, Bool.and_true, ite_true]
      rw [published]
      simpa [fold,List.foldl_append] using (fold_same _ _ _ unchanged (fold initial prior) rfl)

/-- Preserve the sampled effective mode across any number of publications
    while pending or recorded activity covers every check for this session.
    Each sample may see different counts/records and a failed candidate batch. -/
structure Publication where
  pending : Nat
  recordOwners : List Nat
  ready : Bool
  batch : List Event

def sample (f : Fence) (p : Publication) := {f with pending := p.pending, recordOwners := p.recordOwners}

def history (f : Fence) (initial : Option String) (entries : List Event) (xs : List Publication) :=
  xs.foldl (fun log p => publish (sample f p) true p.ready f.session initial log p.batch) entries

theorem while_terminal_live (f : Fence) (initial : Option String) (entries : List Event)
    (xs : List Publication) (live : ∀ p ∈ xs, (sample f p).activity = true) :
    (fold initial (history f initial entries xs)).getD f.fallback = (fold initial entries).getD f.fallback := by
  induction xs generalizing entries with
  | nil => rfl
  | cons p rest ih =>
    have here := active_policy_stable (sample f p) p.ready initial entries p.batch (live p (by simp))
    exact (ih _ (fun a mem => live a (List.mem_cons_of_mem p mem))).trans here

end HarnessSecurity.PtyMode
