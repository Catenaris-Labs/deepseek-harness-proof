import PiTrustStore

namespace HarnessSecurity.PiTrustCache
open Pure

/-- Inputs sampled when the asynchronous resolver runs, after the initial
    resource probe. An exception is represented by a failed completion. -/
structure Sample where
  protectedNow : Bool
  stored : Option Bool
  ui : Bool
  label : String
  parent : String
  hasParent : Bool
  deriving Repr, DecidableEq

def verdict (s : Sample) :=
  let answer := ptChoice s.label s.parent s.hasParent true
  PiTrust.resolved s.stored s.protectedNow s.ui (answer != "unknown") (answer == "true")

def consent (s : Sample) : Prop :=
  s.ui = true ∧ (s.label = "Trust" ∨
    (s.hasParent = true ∧ s.label = "Trust parent folder (" ++ s.parent ++ ")") ∨
    s.label = "Trust (this session only)")

theorem allows_iff (s : Sample) : verdict s = true ↔
    s.stored = some true ∨ (s.stored = none ∧ (s.protectedNow = false ∨ consent s)) := by
  cases s with
  | mk prot disk ui label parent hp =>
    cases disk with
    | some v => cases prot <;> cases v <;> simp [verdict,PiTrust.resolved,piStockTrust]
    | none =>
      cases prot with
      | false => simp [verdict,PiTrust.resolved]
      | true =>
        have exactChoice := PiTrustStore.fresh_prompt_exact label parent hp ui
        simpa [PiTrust.phases,piNeedsTrustDecision,verdict,consent] using exactChoice

structure Receipt where
  ticket : Nat
  cwd : String
  sample : Sample
  deriving Repr, DecidableEq

structure State where
  cache : String → Option Receipt := fun _ => none
  pending : Nat → Option String := fun _ => none

inductive Event
  | enter (ticket : Nat) (cwd : String) (protectedAtStart : Bool)
  | finish (ticket : Nat) (result : Option Sample)
  deriving Repr, DecidableEq

def replace [DecidableEq κ] (map : κ → α) (key : κ) (value : α) (k : κ) :=
  if k = key then value else map k

/-- Ticket names distinguish factory invocations in the scheduling trace.
    Disk reads, settings writes and later failures in the runtime do not
    change the closure's Map. Its only write follows successful resolution. -/
def step (s : State) : Event → State × Option Receipt
  | .enter t cwd p =>
    let launch := piNeedsTrustDecision false (s.cache cwd).isSome p
    ({s with pending := replace s.pending t (if launch then some cwd else none)},none)
  | .finish t outcome =>
    let done_ := {s with pending := replace s.pending t none}
    match s.pending t, outcome with
    | some cwd,some sample =>
      let receipt := ⟨t,cwd,sample⟩
      ({done_ with cache := replace s.cache cwd (some receipt)},some receipt)
    | _,_ => (done_,none)

def run (s : State) : List Event → State
  | [] => s
  | e::es => run (step s e).1 es

def publications (s : State) : List Event → List Receipt
  | [] => []
  | e::es => (step s e).2.toList ++ publications (step s e).1 es

def lastFor (cwd : String) (rs : List Receipt) := rs.reverse.find? (fun r => r.cwd == cwd)

private theorem cache_step (s : State) (e : Event) (cwd : String) :
    (step s e).1.cache cwd = (lastFor cwd (step s e).2.toList).or (s.cache cwd) := by
  cases e with
  | enter => rfl
  | finish t v => cases h : s.pending t <;> cases v <;> simp [step,h,lastFor,replace]; grind

/-- The latest successful resolver publication for the exact lookup key wins.
    In particular, overlapping callbacks are ordered by completion. -/
theorem cache_exact (s : State) (es : List Event) (cwd : String) :
    (run s es).cache cwd = (lastFor cwd (publications s es)).or (s.cache cwd) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [run,ih,cache_step]
    simp only [publications,lastFor,List.reverse_append,List.find?_append]
    cases (publications (step s e).1 es).reverse.find? (fun r => r.cwd == cwd) <;> rfl

/-- In the stock factory's initial trust expression, trustStore.get is on
    the right of two nullish-coalescing operators; neither a cache hit nor
    the protected pre-trust branch evaluates it. The resource probe is
    evaluated before this selection on every factory invocation. -/
def initialDiskRead (cached : Option Bool) (protectedAtStart : Bool) :=
  !piNeedsTrustDecision false cached.isSome protectedAtStart && cached.isNone

theorem initial_disk_read_iff (cached : Option Bool) (p : Bool) :
    initialDiskRead cached p = true ↔ cached = none ∧ p = false := by
  cases cached <;> cases p <;> simp [initialDiskRead,piNeedsTrustDecision]

theorem publication_iff (s : State) (e : Event) (r : Receipt) :
    (step s e).2 = some r ↔ e = .finish r.ticket (some r.sample) ∧ s.pending r.ticket = some r.cwd := by
  cases r with
  | mk t cwd sample =>
    cases e with
    | enter => simp [step]
    | finish n outcome => cases h : s.pending n <;> cases outcome <;> simp [step,h] <;> grind

theorem pending_origin (s : State) (es : List Event) (t : Nat) (cwd : String)
    (started : (run s es).pending t = some cwd) :
    s.pending t = some cwd ∨ ∃ pre post, es = pre ++ .enter t cwd true :: post ∧ (run s pre).cache cwd = none := by
  induction es generalizing s with
  | nil => exact Or.inl started
  | cons e es ih =>
    cases ih _ started with
    | inr source =>
      obtain ⟨pre,post,h,missing⟩ := source
      exact Or.inr ⟨e::pre,post,by simp [h],missing⟩
    | inl now =>
      cases e with
      | enter n k p =>
        by_cases eq : t = n
        · subst n
          simp [step,replace,piNeedsTrustDecision] at now
          obtain ⟨⟨miss,rfl⟩,rfl⟩ := now
          exact Or.inr ⟨[],es,rfl,by simpa [run] using miss⟩
        · exact Or.inl (by simpa [step,replace,eq] using now)
      | finish n result =>
        cases hp : s.pending n <;> cases result <;> by_cases eq : t = n <;> simp_all [step,replace]

private theorem published_at (s : State) (es : List Event) (r : Receipt)
    (mem : r ∈ publications s es) :
    ∃ pre post, es = pre ++ .finish r.ticket (some r.sample) :: post ∧ (run s pre).pending r.ticket = some r.cwd := by
  induction es generalizing s with
  | nil => simp [publications] at mem
  | cons e es ih =>
    rcases List.mem_append.mp mem with first | later
    · have ⟨eq,pending⟩ := (publication_iff s e r).mp (by simpa using first)
      exact ⟨[],es,by simp [eq],pending⟩
    · obtain ⟨pre,post,eq,pending⟩ := ih _ later
      exact ⟨e::pre,post,by simp [eq],pending⟩

def origin (es : List Event) (r : Receipt) : Prop :=
  ∃ pre mid post, es = pre ++ .enter r.ticket r.cwd true :: mid ++ .finish r.ticket (some r.sample) :: post ∧
    (run {} pre).cache r.cwd = none

theorem cached_origin (es : List Event) (cwd : String) (r : Receipt) (hit : (run {} es).cache cwd = some r) :
    r.cwd = cwd ∧ origin es r := by
  rw [cache_exact] at hit
  have last : lastFor cwd (publications {} es) = some r := by simpa using hit
  obtain ⟨before,post,eq,pending⟩ := published_at {} es r (List.mem_reverse.mp (List.mem_of_find?_eq_some last))
  have src := pending_origin {} before r.ticket r.cwd pending
  rcases src with impossible | ⟨pre,mid,shape,miss⟩
  · contradiction
  · exact ⟨by simpa using List.find?_some last,pre,mid,post,by simp [eq,shape,List.append_assoc],miss⟩

/-- Read the file history at the originating resolver, not at the later
    cache hit. The caller supplies the canonical ancestors for that original
    read, exactly as for PiTrustStore.lookup. -/
theorem persisted_origin (s : Sample) (key : String → String) (initial : List PiTrustStore.Entry)
    (writes : List PiTrustStore.Source) (dirs : List String)
    (snapshot : s.stored = (PiTrustStore.lookup key (PiTrustStore.history key initial
      (PiTrustStore.batches writes)) dirs).bind PiTrustStore.Entry.decision)
    (saved : s.stored = some true) : PiTrustStore.SavedAuthority key initial writes dirs := by
  have file := snapshot.symm.trans saved
  have pass := (PiTrust.protected_project_discovery_requires_authority _ false false false).mpr (Or.inl file)
  rcases PiTrustStore.protected_start_authority key initial writes dirs false false false pass with noDisk | origin
  · simp [file] at noDisk
  · exact origin

theorem no_new_publication (s : State) (es : List Event) (cwd : String)
    (other : ∀ r ∈ publications s es, r.cwd ≠ cwd) : (run s es).cache cwd = s.cache cwd := by
  rw [cache_exact]
  have none : lastFor cwd (publications s es) = none := by
    apply List.find?_eq_none.mpr
    intro r mem
    simpa using other r (List.mem_reverse.mp mem)
  simp [none]

/-- Under the stock configuration a cache hit supplies the sole discovery
    phase; the persistent decision and current resource probes may differ. -/
theorem cached_import_authority (es : List Event) (cwd : String) (r : Receipt) (hit : (run {} es).cache cwd = some r)
    (key : String → String) (initial : List PiTrustStore.Entry) (writes : List PiTrustStore.Source) (dirs : List String)
    (snapshot : r.sample.stored = (PiTrustStore.lookup key (PiTrustStore.history key initial
      (PiTrustStore.batches writes)) dirs).bind PiTrustStore.Entry.decision)
    (stored : Option Bool) (start now ui selected positive phase pre : Bool)
    (p : PiExtensions.Paths) (cfg : PiExtensions.ProjectConfig) (user builtins : List PiExtensions.Entry)
    (disabled ok failed cached : List String) (valid : String → Bool) (imp : String)
    (phaseNow : phase ∈ PiTrust.phases (some (verdict r.sample)) stored start now ui selected positive)
    (called : imp ∈ (PiExtensions.runImports p.canonical valid cached (PiExtensions.fileAttempts p pre disabled ok failed
      (PiExtensions.inputs phase cfg user builtins))).1) :
    (∃ e ∈ user ++ builtins, e.enabled = true ∧ p.canonical (p.load (p.merge e.path)) = imp) ∨
    (r.cwd = cwd ∧ origin es r ∧
     ((r.sample.stored = some true ∧ PiTrustStore.SavedAuthority key initial writes dirs) ∨
      (r.sample.stored = none ∧ (r.sample.protectedNow = false ∨ (r.sample.protectedNow = true ∧ consent r.sample))))) := by
  rw [PiTrust.cached_decision_controls_discovery] at phaseNow
  simp only [List.mem_singleton] at phaseNow
  cases hp : phase with
  | true =>
    have causal := cached_origin es cwd r hit
    refine Or.inr ⟨causal.1,causal.2,?_⟩
    rcases (allows_iff _).mp (phaseNow.symm.trans hp) with disk | ⟨absent,decision⟩
    · exact Or.inl ⟨disk,persisted_origin _ _ _ _ _ snapshot disk⟩
    · exact Or.inr ⟨absent,by cases h : r.sample.protectedNow <;> simp_all⟩
  | false =>
    obtain ⟨file,attempt,path⟩ := PiExtensions.each_import_has_requested_path _ _ _ _ _ called
    obtain ⟨e,mem,enabled,_,_,_,eq⟩ := PiExtensions.file_attempt_provenance _ _ _ _ _ _ _ attempt
    exact Or.inl ⟨e,by simpa [hp,PiExtensions.denied_settings_and_discovery] using mem,enabled,by rw [eq,path]⟩

end HarnessSecurity.PiTrustCache
