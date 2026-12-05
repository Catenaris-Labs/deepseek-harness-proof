import KeyAuthorization
import ToolCompletion
import SearchCredentialData
import «SearchCredentialProgram.types»

namespace HarnessSecurity.SearchCredentialResult
open Authorization WebEgress SearchResult SearchCredentialData

/-- The registered tool supplies an AbortSignal, so abortable converts every
    operation rejection to new Error(String(e).replace(/^Error: /u, '')).
    Error.prototype.toString omits the separator for an empty message. -/
def rejectedText (input : String) : String :=
  let prefixText := "Error: "
  let msg := if input.startsWith prefixText then (input.drop prefixText.length).toString else input
  if msg.isEmpty then "Error" else prefixText ++ msg

structure Context where
  parse : String → Option Url
  account : Option Connection
  options : MessageOptions
  base : Stores
  timing : SearchBatch.Timing
  /-- Caller abort observed before/during lookup, or at the absent-key check. -/
  lookupAbort : Bool := false
  /-- String(error) at the source of a store, account or connection failure. -/
  externalFailure : String

structure Secrets where
  sources : KeyAuthorization.Sources
  error : String → Option KeyAuthorization.Fault

def lookup (c : Context) (s : Secrets) :=
  authorize c.parse (messageConnection c.options c.account) (messageRequest c.options)
    (KeyAuthorization.stores s.sources s.error c.base)

def lookupStatus (c : Context) (s : Secrets) :=
  KeyAuthorization.status (KeyAuthorization.read s.sources s.error c.options.reference)

private def decision (a : Attempt) : Authorization.Reply Bound :=
  match a.outcome with
  | .absent => .absent
  | .failed code => .failed code
  | .grant g => .grant g.target

private theorem decision_view (a : Attempt) :
    decision (KeyAuthorization.authorizationView a) = decision a := by
  cases a with | mk _ result => cases result <;> rfl

theorem lookup_agrees (c : Context) (s t : Secrets) (same : lookupStatus c s = lookupStatus c t) :
    (lookup c s).reads = (lookup c t).reads ∧ decision (lookup c s) = decision (lookup c t) := by
  have view := KeyAuthorization.authorization_private c.parse (messageConnection c.options c.account)
    (messageRequest c.options) c.base s.sources t.sources s.error t.error
    (fun conn h => by simp [messageConnection] at h; subst conn; exact same)
  change KeyAuthorization.authorizationView (lookup c s) = KeyAuthorization.authorizationView (lookup c t) at view
  exact ⟨by simpa only [KeyAuthorization.authorizationView] using congrArg Attempt.reads view,
    by simpa only [decision_view] using congrArg decision view⟩

def wrappedFailure (ref : String) (reads : List (String × String)) (st : KeyAuthorization.ReadStatus)
    (external : String) : Failure :=
  let text := match reads.getLast?,st with
    | some ("api-key",name), .rejected why =>
      if name = ref then errorName ++ ": " ++ (KeyAuthorization.invalid owner ref why).message else external
    | _,_ => external
  ⟨wrapCode,wrapped (rejectedText text)⟩

private def failedChild (e : Failure) : SearchBatch.Child := ⟨none,⟨false,.failure e⟩⟩

/-- A single registered search job using the named credential, including failure
    before any request or record. The record callback returns normally. -/
def job (c : Context) (s : Secrets) (q : String) (cap : Nat)
    (quote host : String → String) (wire : Http → Wire) : SearchBatch.Child :=
  if Pure.lookupInterrupted c.lookupAbort false then failedChild ⟨Pure.srAbortedCode,Pure.srAborted⟩ else
    let a := lookup c s
    match a.outcome with
    | .absent => failedChild ⟨missingCode,missing c.options.reference⟩
    | .failed _ => failedChild (wrappedFailure c.options.reference a.reads (lookupStatus c s) c.externalFailure)
    | .grant g => SearchBatch.child c.options q g c.timing cap quote host wire

/-- A network may inspect credentials. Compare the replies sampled at the
    two actual sends, retaining cancellation/no-send in the observation. -/
def wireObservation (c : Context) (s : Secrets) (q : String) (wire : Http → Wire) :=
  if c.lookupAbort then none else
    (messageOut c.options q (lookup c s).outcome c.timing.early c.timing.recording true c.timing.late).sent.map wire

/-- A format refusal reached through the bound key becomes the exact public
    WebError, with no session record, fetch observation or account invalidation. -/
theorem format_refusal (c : Context) (s : Secrets) (q : String) (cap : Nat)
    (quote host : String → String) (wire : Http → Wire)
    (running : c.lookupAbort = false) (fail : (lookup c s).outcome = .failed code)
    (lastRead : (lookup c s).reads.getLast? = some ("api-key",c.options.reference))
    (reason : lookupStatus c s = .rejected why) :
    job c s q cap quote host wire = failedChild ⟨wrapCode,wrapped (rejectedText
      (errorName ++ ": " ++ (KeyAuthorization.invalid owner c.options.reference why).message))⟩ ∧
    wireObservation c s q wire = none := by
  simp [job,wireObservation,WebEgress.messageOut,wrappedFailure,Pure.lookupInterrupted,running,fail,lastRead,reason]

theorem job_private (c : Context) (s t : Secrets) (q : String) (cap : Nat)
    (quote host : String → String) (wl wr : Http → Wire)
    (same : lookupStatus c s = lookupStatus c t)
    (network : wireObservation c s q wl = wireObservation c t q wr) :
    job c s q cap quote host wl = job c t q cap quote host wr := by
  obtain ⟨reads,tag⟩ := lookup_agrees c s t same
  cases abort : c.lookupAbort with
  | true => simp [job,abort,Pure.lookupInterrupted]
  | false =>
    cases l : (lookup c s).outcome <;> cases r : (lookup c t).outcome <;>
      simp [decision,l,r] at tag <;> simp only [job,abort,Pure.lookupInterrupted,Bool.false_eq_true,l,r]
    · rw [reads,same]
    · simp [wireObservation,abort,l,r] at network
      unfold SearchBatch.child
      rw [SearchResult.key_substitution c.options q _ _ _ _ _ _ _ _ _ _ _ _
        (congrArg Bound.kind tag) network]

def batch (queries : List String) (limit cap : Nat) (ctx : String → Context) (s : String → Secrets)
    (quote host : String → String) (wire : String → Http → Wire) (schedule : SearchBatch.Schedule) :=
  SearchBatch.dispatch queries limit cap host (fun q => job (ctx q) (s q) q cap quote host (wire q)) schedule

def SameInputs (queries : List String) (limit : Nat) (ctx : String → Context)
    (s t : String → Secrets) (wl wr : String → Http → Wire) : Prop :=
  ∀ qs, SearchBatch.parse queries limit = .ok qs → ∀ q ∈ qs,
    lookupStatus (ctx q) (s q) = lookupStatus (ctx q) (t q) ∧
    wireObservation (ctx q) (s q) q (wl q) = wireObservation (ctx q) (t q) q (wr q)

theorem batch_private (queries : List String) (limit cap : Nat) (ctx : String → Context)
    (s t : String → Secrets) (quote host : String → String) (wl wr : String → Http → Wire)
    (schedule : SearchBatch.Schedule) (same : SameInputs queries limit ctx s t wl wr) :
    batch queries limit cap ctx s quote host wl schedule = batch queries limit cap ctx t quote host wr schedule := by
  unfold batch SearchBatch.dispatch
  split
  · rfl
  unfold SearchBatch.run
  cases h : SearchBatch.parse queries limit with
  | error => rfl
  | ok qs =>
    apply congrArg (fun cs => SearchBatch.collect qs cs host cap schedule)
    apply List.map_congr_left
    intro q mem
    obtain ⟨st,net⟩ := same qs h q mem
    exact job_private _ _ _ _ _ _ _ _ _ st net

theorem publication_private (queries : List String) (limit cap : Nat) (ctx : String → Context)
    (s t : String → Secrets) (quote host : String → String) (wl wr : String → Http → Wire)
    (schedule : SearchBatch.Schedule) (env : ToolCompletion.Environment) (post cancel invoked : Bool)
    (id : String) (obs : List (Lean.Json → ToolCompletion.Reaction))
    (same : SameInputs queries limit ctx s t wl wr) :
    ToolCompletion.searchPublication env post cancel invoked id obs (batch queries limit cap ctx s quote host wl schedule) =
    ToolCompletion.searchPublication env post cancel invoked id obs (batch queries limit cap ctx t quote host wr schedule) :=
  congrArg _ (batch_private queries limit cap ctx s t quote host wl wr schedule same)

/-- The raw-key specialization only assumes successful lookup and validation
    at the selected references, never that either authorization was granted. -/
theorem raw_publication_private (queries : List String) (limit cap : Nat) (ctx : String → Context)
    (s t : String → Secrets) (quote host : String → String) (wl wr : String → Http → Wire)
    (schedule : SearchBatch.Schedule) (env : ToolCompletion.Environment) (post cancel invoked : Bool)
    (id : String) (obs : List (Lean.Json → ToolCompletion.Reaction))
    (valid : ∀ qs, SearchBatch.parse queries limit = .ok qs → ∀ q ∈ qs, ∀ side ∈ [s q,t q],
      let ref := (ctx q).options.reference
      side.error ref = none ∧ ∃ src raw key, KeyAuthorization.selected side.sources ref = some (src,raw) ∧
        KeyAuthorization.normalize raw = .ok key)
    (network : ∀ qs, SearchBatch.parse queries limit = .ok qs → ∀ q ∈ qs,
      wireObservation (ctx q) (s q) q (wl q) = wireObservation (ctx q) (t q) q (wr q)) :
    ToolCompletion.searchPublication env post cancel invoked id obs (batch queries limit cap ctx s quote host wl schedule) =
    ToolCompletion.searchPublication env post cancel invoked id obs (batch queries limit cap ctx t quote host wr schedule) := by
  apply publication_private
  intro qs h q mem
  have good := valid qs h q mem
  have left := (KeyAuthorization.usable_iff _ _ _).2 (good (s q) (by simp))
  have right := (KeyAuthorization.usable_iff _ _ _).2 (good (t q) (by simp))
  exact ⟨left.trans right.symm,network qs h q mem⟩

end HarnessSecurity.SearchCredentialResult
