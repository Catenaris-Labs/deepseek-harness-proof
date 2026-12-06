import «PiOverlayProgram.types»
import PiRedirect

namespace HarnessSecurity.PiRuntimeOverlay
open PiDeepSeek

/-- A synchronization failure follows the local mutation. Aborting before the
    queued callback enters leaves the map untouched. -/
inductive Phase where | notStarted | synchronized | syncFailed
  deriving BEq, DecidableEq, Repr

inductive Operation where
  | cli (selected : Option String) (key : String) (phase : Phase)
  | set (provider key : String) (phase : Phase)
  | remove (provider : String) (phase : Phase)
  | deleteFinished (provider : String) (storeSucceeded : Bool)
  deriving Repr

structure Mutation where
  provider : String
  value : Option String
  deriving BEq, DecidableEq, Repr

def entered (phase : Phase) (m : Mutation) : Option Mutation :=
  if phase = .notStarted then none else some m

def mutation : Operation → Option Mutation
  | .cli selected key phase =>
    if Pure.overlayCli (!key.isEmpty) selected.isSome = "set" then
      selected.bind fun p => entered phase ⟨p,some key⟩
    else none
  | .set p key phase => entered phase ⟨p,some key⟩
  | .remove p phase => entered phase ⟨p,none⟩
  | .deleteFinished p ok => if ok then some ⟨p,none⟩ else none

abbrev Slots := String → Option String

def applyOp (s : Slots) (op : Operation) : Slots :=
  match mutation op with
  | none => s
  | some m => fun p => if p = m.provider then m.value else s p

def run (initial : Slots) (history : List Operation) := history.foldl applyOp initial

/-- Keep all committed writes to p, including removal as a value of none. -/
def ownWrite (p : String) (op : Operation) : Option (Option String) := do
  let m ← mutation op
  if p = m.provider then some m.value else none

/-- Provider named by the caller, before any decision about committing. -/
def requested : Operation → Option String
  | .cli selected _ _ => selected
  | .set p _ _ | .remove p _ | .deleteFinished p _ => some p

theorem foreign_op_ignored (p : String) (op : Operation) (other : requested op ≠ some p) :
    ownWrite p op = none := by
  cases op with
  | cli selected key phase =>
    cases selected with
    | none => simp [ownWrite, mutation]
    | some target =>
      have neq : p ≠ target := by intro e; exact other (by simp [requested, e])
      cases phase <;> simp [ownWrite, mutation, entered, neq, Option.bind_eq_bind]
  | set target key phase =>
    have neq : p ≠ target := by intro e; exact other (by simp [requested, e])
    cases phase <;> simp [ownWrite, mutation, entered, neq]
  | remove target phase =>
    have neq : p ≠ target := by intro e; exact other (by simp [requested, e])
    cases phase <;> simp [ownWrite, mutation, entered, neq]
  | deleteFinished target ok =>
    have neq : p ≠ target := by intro e; exact other (by simp [requested, e])
    cases ok <;> simp [ownWrite, mutation, neq]

private theorem filter_foreign (p : String) (ops : List Operation) :
    (ops.filter (fun op => requested op == some p)).filterMap (ownWrite p) =
    ops.filterMap (ownWrite p) := by
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    by_cases same : requested op = some p
    · cases h : ownWrite p op <;> simp [same, h, ih]
    · simp [same, ih, foreign_op_ignored p op same]

private theorem one_read (s : Slots) (op : Operation) (p : String) :
    applyOp s op p = (ownWrite p op).getD (s p) := by
  cases h : mutation op with
  | none => simp [applyOp, ownWrite, h]
  | some m => by_cases same : p = m.provider <;> simp [applyOp, ownWrite, h, same]

theorem last_committed_write (s : Slots) (history : List Operation) (p : String) :
    run s history p = ((history.reverse.filterMap (ownWrite p)).head?).getD (s p) := by
  induction history generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change run (applyOp s op) tail p = _
    rw [ih, one_read]
    simp only [List.reverse_cons, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases historyTail : tail.reverse.filterMap (ownWrite p) <;> cases h : ownWrite p op <;> rfl

theorem cli_failed_sync_keeps_selected_key (s : Slots) (p k : String) (nonempty : k ≠ "") :
    applyOp s (.cli (some p) k .syncFailed) p = some k := by
  simp [applyOp, mutation, Pure.overlayCli, nonempty, entered]

theorem cli_without_model (s : Slots) (key : String) (phase : Phase) :
    applyOp s (.cli none key phase) = s := by
  cases h : key.isEmpty <;> simp [applyOp, mutation, Pure.overlayCli, h]

/-- The store callback starts only on the fallback branch. Its result can arrive
    after subsequent map writes and belongs to the read that started it. -/
inductive ReadPlan where | runtime (value : String) | backing (provider : String)
  deriving Repr, BEq, DecidableEq

def plan (s : Slots) (p : String) : ReadPlan :=
  match s p with
  | some v => if Pure.overlayRead v then .runtime v else .backing p
  | none => .backing p

def finish (disk : String → Record) : ReadPlan → Record
  | .runtime v => .key v
  | .backing p => disk p

def effective (s : Slots) (disk : String → Record) (p : String) := finish disk (plan s p)

theorem empty_runtime_falls_back (s : Slots) (p : String) (empty : s p = some "") :
    plan s p = .backing p := by simp [plan,empty,Pure.overlayRead]

theorem snapshot_read (s : Slots) (h : List Operation) (disk : String → Record) (p : String) :
    effective (run s h) disk p =
      match ((h.reverse.filterMap (ownWrite p)).head?).getD (s p) with
      | some k => if Pure.overlayRead k then .key k else disk p
      | none => disk p := by
  simp only [effective, plan, last_committed_write]
  cases ((h.reverse.filterMap (ownWrite p)).head?).getD (s p) with
  | none => rfl
  | some k => cases b : Pure.overlayRead k <;> simp [b, finish]

/-- Every SDK first hop and retry has the same selected-provider credential
    after arbitrary changes to other providers. The compared histories need
    only agree on operations addressed to DeepSeek. -/
theorem other_providers_preserve_fetch (a b : Slots) (as_ bs : List Operation)
    (da db : String → Record) (envA envB : String → Option String)
    (sameInitial : a "deepseek" = b "deepseek")
    (sameRequests : as_.reverse.filter (fun op => requested op == some "deepseek") =
      bs.reverse.filter (fun op => requested op == some "deepseek"))
    (sameDisk : da "deepseek" = db "deepseek") (sameEnv : envA "DEEPSEEK_API_KEY" = envB "DEEPSEEK_API_KEY")
    (model body : String) (budget : Nat) (errors : List Failure) :
    dispatch model body (effective (run a as_) da) envA budget errors =
    dispatch model body (effective (run b bs) db) envB budget errors := by
  have sameWrites := congrArg (List.filterMap (ownWrite "deepseek")) sameRequests
  simp only [filter_foreign] at sameWrites
  have slot : effective (run a as_) da "deepseek" = effective (run b bs) db "deepseek" := by
    rw [snapshot_read, snapshot_read, sameInitial, sameWrites, sameDisk]
  simp only [dispatch, firstHop, grant_from_selected_slot _ _ _ _ slot sameEnv]

/-- At any retry and redirect retaining Authorization, an active nonempty
    runtime key determines its exact header. The origin is the stock API. -/
theorem runtime_key_on_authorized_origin (s : Slots) (disk : String → Record)
    (env : String → Option String) (model body k : String) (active : s "deepseek" = some k)
    (nonempty : k ≠ "") (budget : Nat) (failures : List Failure) (p : Packet)
    (sent : p ∈ dispatch model body (effective s disk) env budget failures)
    (rs : List PiRedirect.Reply) (q : PiRedirect.Hop)
    (wire : q ∈ PiRedirect.hops (PiRedirect.initial p) Pure.piRedirectLimit.toNat rs)
    (v : String) (header : q.auth = some v) :
    q.target.origin = PiRedirect.api.origin ∧ FilesTransport.headerValue ("Bearer " ++ k) = some v := by
  obtain ⟨bound, g, chosen, value⟩ := PiRedirect.all_retries_and_redirects_bind_credential
    _ _ _ _ _ _ _ sent _ _ wire _ header
  have present : effective s disk "deepseek" = .key k := by
    simp [effective, finish, plan, active, nonempty, Pure.overlayRead]
  have grant := stored_key_wins (effective s disk) env k present (by simpa using nonempty)
  rw [grant] at chosen
  cases chosen
  exact ⟨bound,value⟩

private theorem untouched_suffix (initial : Slots) (later : List Operation) (p : String)
    (quiet : ∀ op ∈ later, ownWrite p op = none) : run initial later p = initial p := by
  induction later generalizing initial with
  | nil => rfl
  | cons op tail ih =>
    change run (applyOp initial op) tail p = initial p
    rw [ih _ (fun x mem => quiet x (List.mem_cons_of_mem _ mem)), one_read, quiet op (by simp)]
    rfl

/-- Connect the selected CLI model through any unrelated provider operations
    to the authorization header actually retained at a Fetch hop. -/
theorem cli_key_to_fetch (initial : Slots) (before later : List Operation) (key : String)
    (nonempty : key ≠ "") (quiet : ∀ op ∈ later, ownWrite "deepseek" op = none)
    (disk : String → Record) (env : String → Option String) (model body : String)
    (budget : Nat) (failures : List Failure) (p : Packet)
    (sent : p ∈ dispatch model body
      (effective (run initial (before ++ [.cli (some "deepseek") key .synchronized] ++ later)) disk)
      env budget failures)
    (rs : List PiRedirect.Reply) (q : PiRedirect.Hop)
    (wire : q ∈ PiRedirect.hops (PiRedirect.initial p) Pure.piRedirectLimit.toNat rs)
    (v : String) (present : q.auth = some v) :
    q.target.origin = PiRedirect.api.origin ∧ FilesTransport.headerValue ("Bearer " ++ key) = some v := by
  apply runtime_key_on_authorized_origin _ _ _ _ _ key _ nonempty _ _ _ sent _ _ wire _ present
  have cut : run initial (before ++ [.cli (some "deepseek") key .synchronized] ++ later) =
      run (applyOp (run initial before) (.cli (some "deepseek") key .synchronized)) later := by
    simp [run, List.foldl_append]
  rw [cut, untouched_suffix _ _ _ quiet]
  simp [applyOp, mutation, entered, Pure.overlayCli, nonempty]

end HarnessSecurity.PiRuntimeOverlay
