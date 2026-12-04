import PiGrant
import PiOAuthTransport
import «PiRotationProgram.types»

namespace HarnessSecurity.PiRotation
open PiOAuth PiGrant

/-- API-key overrides and absent OAuth providers take other resolver branches.
    The catalog path returns a credential; ordinary resolution runs toAuth. -/
inductive Use where
  | auth (minimum : Option Float)
  | catalog

def window (x : Option Float) : Float :=
  let base := Float.ofInt Pure.prMinimum
  let n := x.getD 0
  if n.isNaN || base < n then n else base

def needs (use : Use) (now : Float) (s : Stored) : Bool :=
  match use with
  | .auth x => now + window x >= s.expires
  | .catalog => now >= s.expires

def enters (use : Use) (now : Float) (s : Stored) : Bool :=
  match use with
  | .auth x => needs (.auth x) now s
  | .catalog => !(now < s.expires)

def postReject : Use → Float → Stored → Bool
  | .catalog, _, _ => false
  | .auth x, now, s => Pure.prRejectPost x.isSome (needs (.auth x) now s)

def memory (g : Grant) : Stored := ⟨some g.client,g.refresh,g.access,g.scopes,g.expires⟩
/-- JSON.stringify turns nonfinite numbers into null. The expiry comparison on
    a subsequently parsed record coerces null to zero. The in-memory result of
    the writer itself retains the original number. -/
def persisted (g : Grant) : Stored :=
  {memory g with expires := if g.expires.isFinite then g.expires else 0}

structure Call where
  use : Use
  seen : Stored
  sampled : Float
  lockedAt : Float
  grantedAt : Float
  postAt : Float
  response : Response
  /-- Open, lock, read and JSON parsing as observed before entering the callback. -/
  readOK : Bool
  callerLiveAtCallback : Bool
  /-- Lock check and detached lock-wait signal after callback return. -/
  beforeWriteOK : Bool
  writeOK : Bool
  afterWriteOK : Bool
  /-- Resolution of the catalog's abort test before asking for the lock. -/
  catalogLive : Bool

def wantsLock (c : Call) : Bool := enters c.use c.sampled c.seen
def canStart (c : Call) : Bool :=
  wantsLock c && (match c.use with | .catalog => c.catalogLive | _ => true) &&
    c.readOK && c.callerLiveAtCallback

def form (c : Call) (locked : Option Stored) : Option Outbound := do
  guard (canStart c)
  let current ← locked
  guard (needs c.use c.lockedAt current)
  PiOAuth.refresh current

theorem rotation_form (c : Call) (locked : Option Stored) (out : Outbound) :
    form c locked = some out ↔ canStart c = true ∧ ∃ s, locked = some s ∧
      needs c.use c.lockedAt s = true ∧ PiOAuth.refresh s = some out := by
  cases locked with
  | none => cases h : canStart c <;> simp [form,h,guard]
  | some s =>
    cases h : canStart c <;> cases k : needs c.use c.lockedAt s <;> simp [form,h,k,guard]

theorem rotation_transport (c : Call) (locked : Option Stored) (out : Outbound)
    (sent : form c locked = some out) (rs : List PiRedirect.Reply) :
    ∃ s id, locked = some s ∧ s.clientId = some id ∧ id.toList.all JsText.whitespace = false ∧
      out.form = Pure.piRefreshForm id s.refresh ∧
      PiOAuthTransport.formSends (PiRedirect.hops (PiOAuthTransport.first out) Pure.piRedirectLimit.toNat rs) =
        (PiOAuthTransport.destinations PiOAuthTransport.endpoint Pure.piRedirectLimit.toNat rs).map
          (fun dst => (dst,PiOAuthTransport.encodedForm out)) := by
  obtain ⟨_,s,h,_,req⟩ := (rotation_form ..).mp sent
  have issued := PiOAuthTransport.issued_form_trace out (Or.inr ⟨s,req⟩) rs
  obtain ⟨id,client,valid,rfl⟩ := (refresh_sent_iff ..).mp req
  exact ⟨s,id,h,client,valid,rfl,issued⟩

def newGrant (c : Call) (locked : Option Stored) : Option Grant := do
  let _ ← form c locked
  let s ← locked
  (decode false (s.clientId.getD "") c.grantedAt c.response).toOption

def writeArg (c : Call) (locked : Option Stored) : Option Grant :=
  if c.beforeWriteOK then newGrant c locked else none

private theorem option_ok {α ε : Type} (e : Except ε α) (v : α) :
    e.toOption = some v ↔ e = .ok v := by cases e <;> simp [Except.toOption]

theorem write_authority (c : Call) (locked : Option Stored) (g : Grant) :
    writeArg c locked = some g ↔ c.beforeWriteOK = true ∧ canStart c = true ∧
      ∃ s out f, locked = some s ∧ needs c.use c.lockedAt s = true ∧
        PiOAuth.refresh s = some out ∧ c.response = .object f ∧ reason false f = none ∧
        g = projected c.grantedAt (s.clientId.getD "") f := by
  cases locked with
  | none => cases b : c.beforeWriteOK <;> cases e : canStart c <;> simp [writeArg,newGrant,form,b,e,guard]
  | some s =>
    cases b : c.beforeWriteOK <;> cases e : canStart c <;> cases n : needs c.use c.lockedAt s <;>
      cases h : PiOAuth.refresh s <;> simp [writeArg,newGrant,form,b,e,n,h,guard,option_ok,accepted_fields]

inductive Ended where
  | failed | noOAuth | short | obtained (s : Stored)

def checkedPost (c : Call) : Option Stored → Ended
  | none => .noOAuth
  | some s => if postReject c.use c.postAt s then .short else .obtained s

def result (c : Call) (locked : Option Stored) : Ended :=
  if !wantsLock c then .obtained c.seen
  else if !canStart c then match c.use with
    | .catalog => if !c.catalogLive then .noOAuth else .failed
    | _ => .failed
  else if !c.beforeWriteOK || !c.afterWriteOK then .failed
  else match locked with
    | none => .noOAuth
    | some s =>
      if needs c.use c.lockedAt s then
        match newGrant c locked with
        | some g => if c.writeOK then checkedPost c (some (memory g)) else .failed
        | none => .failed
      else checkedPost c locked

/-- The caller may cease waiting even though the credential modification
    continues. This projection records only a delivered access token. -/
def access (callerWon : Bool) (c : Call) (locked : Option Stored) : Option String :=
  if callerWon then none else match result c locked with
    | .obtained s => some s.access
    | _ => none

theorem delivered_source (v : String) (won : Bool) (c : Call) (locked : Option Stored) :
    access won c locked = some v ↔ won = false ∧
      ((wantsLock c = false ∧ c.seen.access = v) ∨
       (canStart c = true ∧ c.beforeWriteOK = true ∧ c.afterWriteOK = true ∧
        ∃ s, locked = some s ∧
          ((needs c.use c.lockedAt s = false ∧ postReject c.use c.postAt s = false ∧ s.access = v) ∨
           (needs c.use c.lockedAt s = true ∧ c.writeOK = true ∧ ∃ g, newGrant c locked = some g ∧
             postReject c.use c.postAt (memory g) = false ∧ g.access = v)))) := by
  cases won
  · cases w : wantsLock c
    · simp [access,result,canStart,w]
    · cases ready : canStart c
      · cases u : c.use <;> cases l : c.catalogLive <;> simp [access,result,w,ready,u,l]
      · cases b : c.beforeWriteOK <;> cases h : c.afterWriteOK <;> simp [access,result,w,ready,b,h]
        cases locked with
        | none => simp
        | some s =>
          cases n : needs c.use c.lockedAt s
          · cases k : postReject c.use c.postAt s <;> simp [n,checkedPost,k]
          · cases ng : newGrant c (some s) with
            | none => simp [n]
            | some g =>
              cases write : c.writeOK <;> cases k : postReject c.use c.postAt (memory g) <;>
                simp [n,checkedPost,k]
              all_goals rfl
  · simp [access]

/-- A failed write may have partially modified the file. A continuation after
    such a failure uses the separately observed parseable record, if any. -/
def nextDisk (c : Call) (locked damaged : Option Stored) : Option Stored :=
  match writeArg c locked with
  | none => locked
  | some g => if c.writeOK then some (persisted g) else damaged

structure Turn where
  call : Call
  damaged : Option Stored

def requests (initial : Option Stored) : List Turn → List Outbound
  | [] => []
  | t :: rest => (form t.call initial).toList ++ requests (nextDisk t.call initial t.damaged) rest

theorem fresh_tail (s : Stored) (ts : List Turn)
    (fresh : ∀ t ∈ ts, needs t.call.use t.call.lockedAt s = false) :
    requests (some s) ts = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := fresh t (by simp)
    have noForm : form t.call (some s) = none := by
      cases k : canStart t.call <;> simp [form,k,h,guard]
    have noWrite : writeArg t.call (some s) = none := by simp [writeArg,newGrant,noForm]
    simp [requests,nextDisk,noForm,noWrite,ih (fun q hq => fresh q (by simp [hq]))]

theorem one_rotation (c : Call) (old damaged : Option Stored) (g : Grant) (out : Outbound) (ts : List Turn)
    (sent : form c old = some out) (writing : writeArg c old = some g) (ok : c.writeOK = true)
    (fresh : ∀ t ∈ ts, needs t.call.use t.call.lockedAt (persisted g) = false) :
    requests old (⟨c,damaged⟩ :: ts) = [out] := by
  simp [requests,nextDisk,sent,writing,ok,fresh_tail _ _ fresh]

def advance (state : Option Stored) (t : Turn) := nextDisk t.call state t.damaged

/-- Every dispatched rotation has a position in the lock-acquisition order.
    Its input is the credential file state obtained by replaying exactly the
    preceding attempts, including post-write failures and rereads after damage. -/
theorem request_position (initial : Option Stored) (ts : List Turn) (out : Outbound) :
    out ∈ requests initial ts ↔ ∃ pre t post, ts = pre ++ t :: post ∧
      form t.call (pre.foldl advance initial) = some out := by
  induction ts generalizing initial with
  | nil => simp [requests]
  | cons t ts ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with this | later
      · exact ⟨[],t,ts,rfl,by simpa using this⟩
      · obtain ⟨pre,u,post,eq,hit⟩ := (ih _).mp later
        exact ⟨t::pre,u,post,by simp [eq],hit⟩
    · rintro ⟨pre,u,post,eq,hit⟩
      cases pre with
      | nil =>
        simp at eq
        obtain ⟨rfl,rfl⟩ := eq
        exact List.mem_append_left _ (by simpa using hit)
      | cons a pre =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        exact List.mem_append_right _ ((ih _).mpr ⟨pre,u,post,tail,hit⟩)

theorem history_wire_authority (initial : Option Stored) (ts : List Turn) (out : Outbound)
    (sent : out ∈ requests initial ts) (rs : List PiRedirect.Reply) :
    ∃ pre t post s id, ts = pre ++ t :: post ∧ pre.foldl advance initial = some s ∧
      s.clientId = some id ∧ id.toList.all JsText.whitespace = false ∧
      out.form = Pure.piRefreshForm id s.refresh ∧
      PiOAuthTransport.formSends (PiRedirect.hops (PiOAuthTransport.first out) Pure.piRedirectLimit.toNat rs) =
        (PiOAuthTransport.destinations PiOAuthTransport.endpoint Pure.piRedirectLimit.toNat rs).map
          (fun dst => (dst,PiOAuthTransport.encodedForm out)) := by
  obtain ⟨pre,t,post,eq,hit⟩ := (request_position ..).mp sent
  obtain ⟨s,id,locked,client,valid,fields,wire⟩ := rotation_transport _ _ _ hit rs
  exact ⟨pre,t,post,s,id,eq,locked,client,valid,fields,wire⟩

inductive Cancellation where
  | waiting | refreshing | none
  deriving DecidableEq

/-- A cancellation observed before the mutation callback fails its first signal
    check. After detachment the file backend uses the already independent
    lock-wait signal. The provider uses its own 15-second timeout. -/
def timed (c : Call) (atTime : Cancellation) : Call :=
  match atTime with
  | .waiting => {c with callerLiveAtCallback := false}
  | _ => c

theorem cancel_while_waiting (c : Call) (locked : Option Stored) :
    form (timed c .waiting) locked = none ∧ writeArg (timed c .waiting) locked = none := by
  simp [form,canStart,timed,guard,writeArg,newGrant]

theorem cancel_during_refresh (c : Call) (locked damaged : Option Stored) :
    form (timed c .refreshing) locked = form c locked ∧
    nextDisk (timed c .refreshing) locked damaged = nextDisk c locked damaged ∧
    access true (timed c .refreshing) locked = none := by
  simp [timed,access]

/-- One attempt by proper-lockfile on the canonical lock directory. Its sole
    recursive retry disables the stale check; Pi can start a new attempt later. -/
inductive Mkdir where
  | created (probeOK : Bool) | existsAlready | failed
  deriving Repr, DecidableEq
inductive Stat where
  | disappeared | failed | mtime (timestamp : Int)
  deriving Repr, DecidableEq

def retryMkdir (now : Int) (stat : Stat) (removed : Bool) : Bool :=
  match stat with
  | .disappeared => true
  | .failed => false
  | .mtime stamp => Pure.prStale stamp now && removed

def claim (now : Int) (first : Mkdir) (stat : Stat) (removed : Bool) (again : Mkdir) : Bool × Bool :=
  match first with
  | .created ok => (false,ok)
  | .failed => (false,false)
  | .existsAlready =>
    if retryMkdir now stat removed then (true,again == .created true) else (false,false)

theorem lock_acquired (now : Int) (first : Mkdir) (stat : Stat) (removed : Bool) (again : Mkdir) :
    (claim now first stat removed again).2 = true ↔ first = .created true ∨
      first = .existsAlready ∧ (stat = .disappeared ∨
        ∃ t, stat = .mtime t ∧ t < now - 30000 ∧ removed = true) ∧ again = .created true := by
  cases first with
  | created ok => cases ok <;> simp [claim]
  | failed => simp [claim]
  | existsAlready =>
    cases stat with
    | disappeared => simp [claim,retryMkdir]
    | failed => simp [claim,retryMkdir]
    | mtime t =>
      by_cases h : t < now - 30000 <;> cases removed <;>
        simp [claim,retryMkdir,Pure.prStale,Pure.prStaleMs,h]

theorem observed_holder_excludes (now stamp : Int) (fresh : now - 30000 ≤ stamp)
    (removed : Bool) (again : Mkdir) :
    claim now .existsAlready (.mtime stamp) removed again = (false,false) := by
  have h : ¬ stamp < now - 30000 := by omega
  simp [claim,retryMkdir,Pure.prStale,Pure.prStaleMs,h]

/-- A lock grant and a successful parse are both necessary for an OAuth send;
    this uses the actual mkdir/probe result, including a raced directory removal. -/
def afterAcquire (c : Call) (grant parsed : Bool) : Call := {c with readOK := grant && parsed}

theorem held_directory_no_send (c : Call) (s : Option Stored) (now stamp : Int)
    (fresh : now - 30000 ≤ stamp) (removed parsed : Bool) (again : Mkdir) :
    form (afterAcquire c (claim now .existsAlready (.mtime stamp) removed again).2 parsed) s = none := by
  rw [observed_holder_excludes now stamp fresh]
  simp [afterAcquire,form,canStart,guard]

end HarnessSecurity.PiRotation
