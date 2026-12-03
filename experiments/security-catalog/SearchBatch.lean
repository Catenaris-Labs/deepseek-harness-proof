import SearchResult
import JsText

namespace HarnessSecurity.SearchBatch
open SearchResult WebEgress Authorization Lean Pure

def parse (queries : List String) (limit : Nat) : Except String (List String) :=
  if queries.isEmpty then .error sbEmptyArgs
  else if sbExcess queries.length limit then .error (sbTooMany (toString limit) (sbNoun limit))
  else if queries.any (fun q => (JsText.trim q).isEmpty) then .error sbBlankArgs
  else .ok queries.eraseDups

def invalid (violation : String) : Json :=
  let msg := sbInvalidMsg violation
  let info := Json.mkObj [("code",toJson sbInvalidCode),("name",toJson sbInvalidName)]
  let err := Json.mkObj [("info",info),("message",toJson msg)]
  Json.mkObj [("isError",toJson true),("error",err),
    ("content",Json.arr #[Json.mkObj [("type",toJson "text"),("text",toJson (srErrorContent msg))]])]

/-- A DeepSeek Messages page has sources and no free-form answer. Enumerate
    ranked candidates by rank first, then by the original query index. -/
def ranked (pages : List Page) :=
  let height := pages.foldl (fun n p => max n p.sources.length) 0
  (List.range height).flatMap fun rank => pages.filterMap fun p => p.sources[rank]?

def addUnique (seen : List Source) (src : Source) :=
  if seen.any (fun s => s.url == src.url) then seen else seen ++ [src]

def merge (host : String → String) (cap : Nat) (pages : List Page) : Page :=
  let unique := (ranked pages).foldl addUnique []
  renderPage host (unique.take cap) (sbClipped (pages.any Page.truncated) (cap < unique.length))

theorem merged_source_bound (host : String → String) (cap : Nat) (pages : List Page) :
    (merge host cap pages).sources.length ≤ cap := by simp [merge,renderPage]

private theorem add_unique_urls (xs : List Source) (s : Source) (h : (xs.map Source.url).Nodup) :
    ((addUnique xs s).map Source.url).Nodup := by
  unfold addUnique
  split
  · exact h
  · rename_i fresh
    simp_all [List.nodup_append,List.any_eq_true]

theorem merged_urls_unique (host : String → String) (cap : Nat) (pages : List Page) :
    ((merge host cap pages).sources.map Source.url).Nodup := by
  have aux (ys acc : List Source) (h : (acc.map Source.url).Nodup) :
      ((ys.foldl addUnique acc).map Source.url).Nodup := by
    induction ys generalizing acc with
    | nil => exact h
    | cons hd tl ih => exact ih _ (add_unique_urls _ _ h)
  change (((ranked pages).foldl addUnique []).take cap |>.map Source.url).Nodup
  rw [List.map_take]
  exact (aux _ [] (by simp)).take

structure Child where
  journal : Option Json
  finished : Finished
  deriving BEq

/-- Public execution choices for one normally authorized search. The request
    recorder returns normally; either abort checkpoint may prevent dispatch. -/
structure Timing where
  early : Bool := false
  recording : Bool := true
  late : Bool := false
  hasReject : Bool := false

def child (o : MessageOptions) (q : String) (issued : Issued) (t : Timing)
    (cap : Nat) (quote host : String → String) (wire : Http → Wire) : Child :=
  let c := call o q issued t.early t.recording true t.late t.hasReject cap quote host wire
  ⟨c.journal,c.finished.getD ⟨false,.failure ⟨srAbortedCode,srAborted⟩⟩⟩

def failed : Result → Option Failure | .failure e => some e | _ => none
def succeeded : Result → Option Page | .success p => some p | _ => none

structure Schedule where
  /-- Indices of completed append calls, in the order observed by the journal. -/
  recorded : List Nat
  /-- Prefix of the order in which the callbacks of the mapped promises settle. -/
  settled : List Nat
  /-- Caller signal sampled when dispatch examines the returned candidate. -/
  callerCancelled : Bool := false
  /-- Caller/wrapper fused signal at the entry check in dispatchToolBody. -/
  beforeBody : Bool := false

def failures (xs : List Child) (order : List Nat) :=
  order.filterMap fun i => xs[i]?.bind fun c => failed c.finished.result

structure View where
  started : List String
  journals : List Json
  /-- Per settled query only. This records which invalidations were attempted. -/
  rejections : List (Nat × Bool)
  firstAbort : Option Failure
  returned : Option Json
  deriving BEq

def abortEnvelope (before : Bool) : Json :=
  let (name,code,msg,text) := if before then (sbPreAbortName,sbPreAbortCode,sbPreAbortMsg,sbPreAbortContent)
    else (sbAbortName,sbAbortCode,sbAbortMsg,sbAbortContent)
  let info := Json.mkObj [("name",toJson name),("code",toJson code)]
  Json.mkObj [("isError",toJson true),("error",Json.mkObj [("message",toJson msg),("info",info)]),
    ("content",Json.arr #[Json.mkObj [("type",toJson "text"),("text",toJson text)]])]

def collect (qs : List String) (xs : List Child) (host : String → String) (cap : Nat) (s : Schedule) : View :=
  let error := (failures xs s.settled).head?
  let single := sbSingle qs.length
  let done_ := (List.range qs.length).all s.settled.contains
  let output := if !done_ then none else some (match error with
    | some e => envelope (.failure e)
    | none => if s.callerCancelled then abortEnvelope false else
      let pages := xs.filterMap fun c => succeeded c.finished.result
      envelope (.success (if single then pages.headD (renderPage host [] false) else merge host cap pages)))
  ⟨qs,s.recorded.filterMap (fun i => xs[i]?.bind Child.journal),
    s.settled.filterMap (fun i => xs[i]?.map fun c => (i,c.finished.rejectCalled)),
    if single then none else error,output⟩

def run (queries : List String) (queryCap resultCap : Nat) (host : String → String)
    (job : String → Child) (s : Schedule) : View :=
  match parse queries queryCap with
  | .error msg => ⟨[],[],[],none,some (invalid msg)⟩
  | .ok qs => collect qs (qs.map job) host resultCap s

def dispatch (queries : List String) (ql cap : Nat) (host : String → String)
    (job : String → Child) (s : Schedule) : View :=
  if s.beforeBody then ⟨[],[],[],none,some (abortEnvelope true)⟩ else run queries ql cap host job s

theorem pre_cancel_no_calls (queries : List String) (ql cap : Nat) (host : String → String)
    (job : String → Child) (s : Schedule) (h : s.beforeBody = true) :
    dispatch queries ql cap host job s = ⟨[],[],[],none,some (abortEnvelope true)⟩ := by simp [dispatch,h]

theorem cancelled_success (qs : List String) (xs : List Child) (host : String → String) (cap : Nat) (s : Schedule)
    (done_ : (List.range qs.length).all s.settled.contains = true) (ok : failures xs s.settled = [])
    (cancel : s.callerCancelled = true) :
    (collect qs xs host cap s).returned = some (abortEnvelope false) := by simp [collect,done_,ok,cancel]

theorem accepted_queries_exact (queries qs : List String) (limit : Nat)
    (h : parse queries limit = .ok qs) :
    qs = queries.eraseDups ∧ queries.length ≤ limit ∧
    (∀ q ∈ queries, (JsText.trim q).isEmpty = false) := by
  unfold parse at h
  split at h <;> simp_all
  split at h <;> simp_all [sbExcess]
  split at h <;> simp_all

theorem invalid_starts_nothing (queries : List String) (ql rl : Nat) (host : String → String)
    (job : String → Child) (s : Schedule) (msg : String) (h : parse queries ql = .error msg) :
    run queries ql rl host job s = ⟨[],[],[],none,some (invalid msg)⟩ := by simp [run,h]

theorem waits_for_every_query (qs : List String) (xs : List Child) (host : String → String)
    (cap : Nat) (s : Schedule) :
    (collect qs xs host cap s).returned.isSome = true ↔ ∀ i < qs.length, i ∈ s.settled := by
  simp [collect]

theorem failure_order_stable (xs : List Child) (before after : List Nat) (e : Failure)
    (h : (failures xs before).head? = some e) :
    (failures xs (before ++ after)).head? = some e := by
  simp only [failures,List.filterMap_append]
  unfold failures at h
  cases l : List.filterMap _ before <;> simp_all

theorem first_failure_cancels_siblings (qs : List String) (xs : List Child)
    (host : String → String) (cap : Nat) (s : Schedule) (batch : 1 < qs.length) :
    (collect qs xs host cap s).firstAbort = (failures xs s.settled).head? := by
  simp [collect,sbSingle,show (qs.length : Int) ≠ 1 by omega]

theorem first_failure_returned (qs : List String) (xs : List Child) (host : String → String)
    (cap : Nat) (s : Schedule) (e : Failure)
    (complete : (List.range qs.length).all s.settled.contains = true)
    (h : (failures xs s.settled).head? = some e) :
    (collect qs xs host cap s).returned = some (envelope (.failure e)) := by simp [collect,complete,h]

theorem success_order_independent (qs : List String) (xs : List Child) (host : String → String)
    (cap : Nat) (s t : Schedule)
    (cs : (List.range qs.length).all s.settled.contains = true)
    (ct : (List.range qs.length).all t.settled.contains = true)
    (hs : failures xs s.settled = []) (ht : failures xs t.settled = [])
    (cancel : s.callerCancelled = t.callerCancelled) :
    (collect qs xs host cap s).returned = (collect qs xs host cap t).returned := by simp [collect,cs,ct,hs,ht,cancel]

/-- Per-query credentials may change independently. The two networks may
    consult the authorization headers; equal observations are required only
    for requests actually sent by the admitted queries. -/
theorem batch_key_substitution (queries : List String) (ql cap : Nat) (o : MessageOptions)
    (left right : String → Issued) (t : String → Timing) (quote host : String → String)
    (wire₁ wire₂ : String → Http → Wire) (s : Schedule)
    (same : ∀ qs, parse queries ql = .ok qs → ∀ q ∈ qs,
      (left q).target.kind = (right q).target.kind ∧
      (messageOut o q (.grant (left q)) (t q).early (t q).recording true (t q).late).sent.map (wire₁ q) =
      (messageOut o q (.grant (right q)) (t q).early (t q).recording true (t q).late).sent.map (wire₂ q)) :
    dispatch queries ql cap host (fun q => child o q (left q) (t q) cap quote host (wire₁ q)) s =
    dispatch queries ql cap host (fun q => child o q (right q) (t q) cap quote host (wire₂ q)) s := by
  unfold dispatch
  split
  · rfl
  rename_i entered
  unfold run
  cases h : parse queries ql with
  | error => rfl
  | ok qs =>
    apply congrArg (fun cs => collect qs cs host cap s)
    apply List.map_congr_left
    intro q mem
    obtain ⟨kind,reply⟩ := same qs h q mem
    simp only [child,key_substitution o q _ _ _ _ _ _ _ _ _ _ _ _ kind reply]

end HarnessSecurity.SearchBatch
