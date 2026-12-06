import Waterfall
import FileWrite

namespace HarnessSecurity.ApprovedWrite
open FileWrite ApprovalLifetime

inductive ReplaceReply | ok | missing | failed deriving DecidableEq, Repr

/-- Outcomes of host calls on the destination. The same replacement reply
    governs both its success and whether the Windows fallback is reached. -/
structure Replies where
  link : Bool
  replace : ReplaceReply
  rename : Bool

def returned (r : Replies) : Operation → Bool
  | .link => r.link
  | .replace => r.replace == .ok
  | .rename => r.rename

def completed (h : Host) (p : Option Escalation.Policy) (t : Target) (i : Intent)
    (v : IOView) (r : Replies) (content : String) : List Attempt :=
  (publish h p t i {v with missingOnReplace := r.replace == .missing} content).filter
    (fun a => returned r a.operation)

private theorem operations_bound (i : Intent) (os : String) (hasMode : Bool) (r : Replies) :
    ((operations i os hasMode (r.replace == .missing)).filter (returned r)).length ≤ 1 := by
  obtain ⟨l,w,n⟩ := r
  by_cases create : i = .create <;> cases hw : Pure.fwReplace os hasMode <;>
    cases w <;> cases l <;> cases n <;> simp [operations,create,hw] <;> decide

theorem completed_at_most_once (h : Host) (p : Option Escalation.Policy) (t : Target)
    (i : Intent) (v : IOView) (r : Replies) (content : String) :
    (completed h p t i v r content).length ≤ 1 := by
  cases p with
  | none => simp [completed,publish]
  | some p =>
    cases ht : checked h p t with
    | none => simp [completed,publish,ht]
    | some actual =>
      cases hs : v.probe actual.key with
      | none => simp [completed,publish,ht,hs]
      | some state =>
        by_cases pass : (compatible i state && v.staged actual.key) = true
        · simp [completed,publish,ht,hs,pass]
          rw [List.filter_map,List.length_map]
          exact
            operations_bound i v.platform _ r
        · simp [completed,publish,ht,hs,pass]

structure WriteArgs where
  path : String
  content : String

/-- Observations for one invocation after argument parsing. A failed initial
    resolution or unavailable policy prevents all publication calls. -/
structure Run where
  resolveInput : String → Option Target
  host : Host
  policy : Option Escalation.Policy
  intent : Intent
  io : IOView
  replies : Replies

def writes (e : ApprovalLifetime.Entry WriteArgs) (run : Run) : List Attempt := Id.run do
  if e.capture.tool != "write" then return []
  let some target := run.resolveInput e.capture.args.path | return []
  return completed run.host run.policy target run.intent run.io run.replies e.capture.args.content

theorem writes_bound (e : ApprovalLifetime.Entry WriteArgs) (run : Run) : (writes e run).length ≤ 1 := by
  by_cases tool : e.capture.tool = "write"
  · cases ht : run.resolveInput e.capture.args.path with
    | none => simp [writes,tool,ht]
    | some t => simpa [writes,tool,ht] using completed_at_most_once run.host run.policy t run.intent run.io run.replies e.capture.args.content
  · simp [writes,tool]

theorem write_uses_capture (e : ApprovalLifetime.Entry WriteArgs) (run : Run) (a : Attempt) (hit : a ∈ writes e run) :
    e.capture.tool = "write" ∧ a.content = e.capture.args.content ∧
      ∃ t p actual, run.resolveInput e.capture.args.path = some t ∧ run.policy = some p ∧
        checked run.host p t = some actual ∧ a.path = actual.key := by
  by_cases tool : e.capture.tool = "write"
  · cases ht : run.resolveInput e.capture.args.path with
    | none => simp [writes,tool,ht] at hit
    | some t =>
      have kept : a ∈ completed run.host run.policy t run.intent run.io run.replies e.capture.args.content := by simpa [writes,tool,ht] using hit
      have source := (List.mem_filter.mp kept).1
      obtain ⟨p,actual,_,hp,hc,_,_,_,path,content,_⟩ := publication_bound _ _ _ _ _ _ _ source
      exact ⟨tool,content,t,p,actual,rfl,hp,hc,path⟩
  · simp [writes,tool] at hit

abbrev Claim := String × ApprovalLifetime.Entry WriteArgs

/-- Keep the actual captured registration and each successful destination call.
    Native invocations and destination results are neither truncated nor deduplicated. -/
def publications (claims : List Claim) (dispatch : Claim → Waterfall.Dispatch) (host : Claim → Run) :=
  claims.flatMap fun c =>
    (List.replicate (Waterfall.nativeCount (dispatch c)) c).flatMap fun body =>
      (writes body.2 (host body)).map fun effect => (body,effect)

def stamps (claims : List Claim) (dispatch : Claim → Waterfall.Dispatch) (host : Claim → Run) :=
  (publications claims dispatch host).map fun (c,_) => (c.1,c.2.epoch)

/-- With an initially empty registry the actual bytes and checked destination
    can be traced back to an installed write capture at the same wire ID. -/
theorem publication_origin (xs : List (Action WriteArgs)) (dispatch : Claim → Waterfall.Dispatch)
    (host : Claim → Run) (c : Claim) (a : Attempt)
    (seen : (c,a) ∈ publications (history xs (fun _ => ⟨0,none⟩)) dispatch host) :
    c.2 ∈ installations c.1 xs ⟨0,none⟩ ∧ c.2.capture.tool = "write" ∧
    a.content = c.2.capture.args.content ∧
    ∃ t p actual, (host c).resolveInput c.2.capture.args.path = some t ∧
      (host c).policy = some p ∧ checked (host c).host p t = some actual ∧ a.path = actual.key := by
  obtain ⟨claim,member,bodies⟩ := List.mem_flatMap.mp seen
  obtain ⟨body,invoked,effects⟩ := List.mem_flatMap.mp bodies
  obtain ⟨effect,written,eq⟩ := List.mem_map.mp effects
  cases eq
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp invoked
  refine ⟨authorized_capture_was_installed _ _ _ ?_,write_uses_capture _ _ _ written⟩
  apply List.mem_filterMap.mpr
  exact ⟨_,member,by simp⟩

/-- Reorder the approved continuations before running the filesystem model.
    The host observations are indexed by the concrete invocation, so they may
    encode what each invocation saw in this particular execution. -/
theorem reordered_publications (first second : List Claim) (dispatch : Claim → Waterfall.Dispatch)
    (host : Claim → Run) (order : first.Perm second) :
    (publications first dispatch host).Perm (publications second dispatch host) :=
  order.flatMap (fun _ _ => List.Perm.refl _)

/-- For a concrete syscall receipt, the matching approval is in the gateway
    history, dispatch reached its body, and that very body's write returned
    this receipt. Every such receipt appears even after reordering the claims. -/
theorem scheduled_receipt_iff (xs : List (Action WriteArgs)) (table : Table WriteArgs)
    (claims : List Claim) (dispatch : Claim → Waterfall.Dispatch) (host : Claim → Run)
    (order : claims.Perm (history xs table)) (c : Claim) (a : Attempt) :
    (c,a) ∈ publications claims dispatch host ↔
      c ∈ history xs table ∧ Waterfall.nativeCount (dispatch c) = 1 ∧ a ∈ writes c.2 (host c) := by
  rw [(reordered_publications _ _ dispatch host order).mem_iff]
  constructor
  · intro seen
    obtain ⟨claim,member,bodies⟩ := List.mem_flatMap.mp seen
    have bound := Waterfall.native_count_le_one (dispatch claim)
    obtain ⟨body,invoked,effects⟩ := List.mem_flatMap.mp bodies
    obtain ⟨effect,written,eq⟩ := List.mem_map.mp effects
    cases eq
    obtain ⟨nonzero,rfl⟩ := List.mem_replicate.mp invoked
    exact ⟨member,by omega,written⟩
  · rintro ⟨member,entered,written⟩
    apply List.mem_flatMap.mpr
    refine ⟨c,member,List.mem_flatMap.mpr ⟨c,by simp [entered],?_⟩⟩
    exact List.mem_map.mpr ⟨a,written,rfl⟩

private theorem stamps_sublist (claims : List Claim) (dispatch : Claim → Waterfall.Dispatch)
    (host : Claim → Run) :
    (stamps claims dispatch host).Sublist (claims.map fun c => (c.1,c.2.epoch)) := by
  induction claims with
  | nil => simp [stamps,publications]
  | cons c cs ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Waterfall.native_count_le_one (dispatch c)) with zero | one
    · simpa [stamps,publications,zero] using ih.cons (c.1,c.2.epoch)
    · have bound := writes_bound c.2 (host c)
      cases w : writes c.2 (host c) with
      | nil => simpa [stamps,publications,one,w] using ih.cons (c.1,c.2.epoch)
      | cons a tail =>
        have empty : tail = [] := by simpa [w] using bound
        simpa [stamps,publications,one,w,empty] using ih.cons_cons (c.1,c.2.epoch)

/-- Any ordering of completed destination publications has distinct approval
    lifetimes, including when one wire ID is registered several times. -/
theorem one_publication_per_approval (xs : List (Action WriteArgs)) (table : Table WriteArgs)
    (dispatch : Claim → Waterfall.Dispatch) (host : Claim → Run) (actual : List (String × Nat))
    (schedule : actual.Perm (stamps (history xs table) dispatch host)) : actual.Nodup :=
  reordered_body_schedule_safe xs table _ actual (stamps_sublist _ dispatch host) schedule

/-- Claim scheduling can permute whole executions before the host reports any
    receipts. The successful calls computed from that schedule still have
    distinct registration identities. -/
theorem scheduled_approvals_unique (xs : List (Action WriteArgs)) (table : Table WriteArgs)
    (claims : List Claim) (dispatch : Claim → Waterfall.Dispatch) (host : Claim → Run)
    (order : claims.Perm (history xs table)) : (stamps claims dispatch host).Nodup :=
  one_publication_per_approval xs table dispatch host _
    ((reordered_publications _ _ dispatch host order).map
      (fun row : Claim × Attempt => (row.1.1,row.1.2.epoch)))

end HarnessSecurity.ApprovedWrite
