import Interrupt
import ChildSettlement
import PromptCheckpoint
import «RelayProgram.types»

namespace HarnessSecurity.Relay
open Interrupt Pure

structure World where
  state : State
  draining : Bool
  closingRoot : Agent → Bool
  path : String → Option String
  activationRef : String → Nat

def admitting (w : World) (a : Agent) : Option Agent := do
  guard (!w.draining)
  let root ← rootOf w.state a
  guard (!w.closingRoot root && !((w.state.resident a.id).any Activation.closing))
  return root

theorem admitting_live {w : World} {a root : Agent} (ok : admitting w a = some root) :
    rootOf w.state a = some root ∧ w.state.live a.id = some a := by
  cases d : w.draining <;> simp [admitting,d] at ok
  cases found : rootOf w.state a with
  | none => simp [found] at ok
  | some result =>
    by_cases gate : w.closingRoot result = false ∧ (w.state.resident a.id).any Activation.closing = false
    · simp [found,gate.1,gate.2] at ok
      subst root
      exact ⟨rfl,((exact_root ..).mp found).1⟩
    · simp [found,gate] at ok

structure Message where
  senderId : String
  kind : String
  form : String
  prefixText : String
  body : String
  deriving DecidableEq, Repr

structure Envelope where
  sender : Agent
  root : Agent
  target : String
  direct : Bool
  capture : Nat
  message : Message

def address (p : Option String) (id : String) : String :=
  match p with | some "" => ciLead | some s => s | none => id

def prepare (w : World) (sender : Agent) (target body : String) : Option Envelope := do
  let root ← admitting w sender
  guard (sender.id ≠ target)
  let act := w.state.resident sender.id
  let direct := relayDirect (act.bind (fun a => localAgent a.execution)).isSome
    (decide ((act.bind (fun a => a.ancestors.getLast?)) = some target))
  let path := if sender = root then some "" else w.path sender.id
  return ⟨sender,root,target,direct,w.activationRef sender.id,⟨sender.id,relayKind,relayForm,"Agent " ++ address path sender.id ++ " sent a message: ",body⟩⟩

theorem prepared_origin {w : World} {a : Agent} {key body : String} {e : Envelope}
    (ok : prepare w a key body = some e) :
    e.sender = a ∧ e.target = key ∧ e.capture = w.activationRef a.id ∧ a.id ≠ key ∧
    e.message.senderId = a.id ∧ e.message.body = body ∧ e.message.kind = "agent-message" ∧
    e.message.form = "relay" ∧ rootOf w.state a = some e.root ∧
    (e.direct = true ↔ ∃ act, w.state.resident a.id = some act ∧
      (localAgent act.execution).isSome = true ∧ act.ancestors.getLast? = some key) := by
  cases init : admitting w a with
  | none => simp [prepare,init] at ok
  | some root =>
    by_cases other : a.id ≠ key
    · simp [prepare,init,other] at ok; subst e
      have live := (admitting_live init).1
      cases w.state.resident a.id <;> simp [relayKind,relayForm,relayDirect,live,other]
    · simp [prepare,init,other] at ok

/-- One completed acquisition of the target lock. The observations for lookup
    and final admission can differ. Cold names this attempt's reconstructed
    instance, verified creation observations, and successful materialization. -/
structure Cold where
  agent : Agent
  child : Observation
  reads : List Read

structure Round where
  entry : World
  lookup : State
  cutoff : World
  liveSignal : Bool
  cold : Option Cold
  structured : Agent → Option Bool
  callbacksReturn : Bool

inductive Choice | retry | target (a : Agent)
  deriving DecidableEq, Repr

def choose (e : Envelope) (r : Round) : Option Choice := do
  if e.target = e.root.id then return .target e.root
  match r.lookup.resident e.target with
  | some a =>
    guard (a.root = e.root)
    let localTarget ← localAgent a.execution
    if a.closing then return .retry
    return .target localTarget
  | none =>
    let c ← r.cold
    let _ ← restored e.root (.localAgent c.agent) c.child c.reads
    return .target c.agent

/-- Only a local activation takes the structured-result input gate.
    sendWaking can also deliver directly to a root without such an activation. -/
def receiveOpen (e : Envelope) (r : Round) (dest : Agent) : Bool :=
  if e.target = e.root.id then
    match r.cutoff.state.resident e.root.id with
    | none => true
    | some a => localAgent a.execution != some dest || r.structured dest != some false
  else r.structured dest != some false

structure Receipt where
  target : Agent
  message : Message
  id : String
  deriving DecidableEq, Repr

/-- A result describes the successful onAccepted callback, including the id
    of the recipient-facing message. An exception after that callback in
    cold activation acceptance can still prevent a tool return. -/
def send (e : Envelope) (id : String) : List Round → Option Receipt
  | [] => none
  | r :: rest => do
    let _ ← admitting r.entry e.root
    guard r.liveSignal
    match ← choose e r with
    | .retry => send e id rest
    | .target recipient =>
      let _ ← admitting r.cutoff e.sender
      let _ ← admitting r.cutoff e.root
      guard (receiveOpen e r recipient && r.callbacksReturn)
      return ⟨recipient,e.message,id⟩

theorem send_origin (e : Envelope) (id : String) (rs : List Round) (out : Receipt)
    (ok : send e id rs = some out) :
    out.id = id ∧ out.message = e.message ∧ ∃ r ∈ rs,
      choose e r = some (.target out.target) ∧ r.liveSignal = true ∧
      r.cutoff.state.live e.sender.id = some e.sender ∧ r.cutoff.state.live e.root.id = some e.root := by
  induction rs with
  | nil => simp [send] at ok
  | cons r rs ih =>
    cases start : admitting r.entry e.root <;> cases signal : r.liveSignal <;> simp [send,start,signal] at ok
    rename_i root
    cases c : choose e r with
    | none => simp [c] at ok
    | some selected =>
      cases selected with
      | retry =>
        simp [c] at ok
        obtain ⟨key,msg,w,mem,ev⟩ := ih ok
        exact ⟨key,msg,w,List.mem_cons_of_mem _ mem,ev⟩
      | target dest =>
        cases a : admitting r.cutoff e.sender <;> cases b : admitting r.cutoff e.root <;>
          simp [c,a,b] at ok
        cases flag : receiveOpen e r dest <;> cases cb : r.callbacksReturn <;> simp [flag,cb] at ok
        subst out
        exact ⟨rfl,rfl,r,by simp,c,signal,(admitting_live a).2,(admitting_live b).2⟩

theorem chosen_member (e : Envelope) (r : Round) (dest : Agent)
    (ok : choose e r = some (.target dest)) :
    (e.target = e.root.id ∧ dest = e.root) ∨
    (∃ a, r.lookup.resident e.target = some a ∧ a.root = e.root ∧
      localAgent a.execution = some dest ∧ a.closing = false) ∨
    (∃ c edges, r.lookup.resident e.target = none ∧ r.cold = some c ∧ dest = c.agent ∧
      creationPath e.root.id [c.child.id] c.child c.reads = some edges ∧ ReadChain e.root.id c.child c.reads edges) := by
  by_cases top : e.target = e.root.id
  · simp [choose,top] at ok; exact Or.inl ⟨top,ok.symm⟩
  · right
    cases lookup : r.lookup.resident e.target with
    | some a =>
      left
      by_cases same : a.root = e.root <;> cases loc : localAgent a.execution <;> cases cl : a.closing <;>
        simp_all [choose]
    | none =>
      right
      cases cold : r.cold with
      | none => simp [choose,top,lookup,cold] at ok
      | some c =>
        cases path : creationPath e.root.id [c.child.id] c.child c.reads with
        | none => simp [choose,restored,top,lookup,cold,path] at ok
        | some edges =>
          simp [choose,restored,top,lookup,cold,path] at ok
          exact ⟨c,edges,rfl,rfl,ok.symm,path,(creation_evidence _ _ _ _ _ path).1⟩

/-- Transitions are per captured local activation. Callbacks on a replaced
    activation do not update the replacement. Order is callback order. -/
inductive Event
  | submit (e : Envelope) (id : String) (rounds : List Round)
  | claim
  | journal (kind : String)

def write (epoch : Agent × Nat) : Event → Option Bool
  | .claim => some false
  | .journal kind => if relayReset kind then some false else none
  | .submit e id rs =>
    if (e.sender,e.capture) = epoch && e.direct && (send e id rs).isSome then some true else none

def remember (epoch : Agent × Nat) (history : List Event) :=
  history.foldl (fun prev ev => (write epoch ev).getD prev) false

theorem last_parent_delivery (epoch : Agent × Nat) (history : List Event) :
    remember epoch history = true ↔ ∃ before e id rs after,
      history = before ++ [.submit e id rs] ++ after ∧ (e.sender,e.capture) = epoch ∧ e.direct = true ∧
      (send e id rs).isSome = true ∧ ∀ ev ∈ after, write epoch ev = none := by
  induction history using List.reverseRecOn with
  | nil => simp [remember]
  | append_singleton xs v ih =>
    have step : remember epoch (xs ++ [v]) = (write epoch v).getD (remember epoch xs) := by simp [remember]
    rw [step]
    constructor
    · intro h
      cases value : write epoch v with
      | none =>
        obtain ⟨pre,e,id,rs,post,eq,props⟩ := ih.mp (by simpa [value] using h)
        exact ⟨pre,e,id,rs,post++[v],by simp [eq,List.append_assoc],props.1,props.2.1,props.2.2.1,by
          intro ev he
          rcases List.mem_append.mp he with h | h
          · exact props.2.2.2 ev h
          · simpa [List.mem_singleton.mp h] using value⟩
      | some flag =>
        cases flag <;> simp [value] at h
        cases v with
        | claim => simp [write] at value
        | journal k => simp [write] at value
        | submit e id rs =>
          by_cases chosen : (e.sender,e.capture) = epoch ∧ e.direct = true ∧ (send e id rs).isSome = true
          · exact ⟨xs,e,id,rs,[],by simp,chosen.1,chosen.2.1,chosen.2.2,by simp⟩
          · simp [write,Bool.and_assoc,chosen] at value
    · rintro ⟨pre,e,id,rs,post,eq,owner,direct,delivered,quiet⟩
      have stable (ls : List Event) (prev : Bool) (h : ∀ ev ∈ ls, write epoch ev = none) :
          ls.foldl (fun p ev => (write epoch ev).getD p) prev = prev := by
        induction ls generalizing prev with
        | nil => rfl
        | cons x xs ih => simp [List.foldl,h x (by simp),ih _ (fun a ha => h a (by simp [ha]))]
      rw [← step,eq]
      unfold remember
      rw [List.foldl_append, stable post _ quiet]
      simp [List.foldl_append,write,owner,direct,delivered]

/-- Captured execution context, pre-lookup state, and the state when the
    name has resolved and sendMessage starts. -/
structure Call where
  sender : Option Agent
  before : State
  catalog : Catalog
  start : World
  name : String
  body : String
  id : String
  rounds : List Round

def Call.envelope (c : Call) : Option Envelope := do
  let a ← c.sender
  let target ← resolveName c.before a c.catalog c.name
  prepare c.start a target c.body

def Call.receipt (c : Call) : Option Receipt := do
  let e ← c.envelope
  send e c.id c.rounds

theorem relay_receipt_origin (c : Call) (out : Receipt) (ok : c.receipt = some out) :
    ∃ a key e r, c.sender = some a ∧ resolveName c.before a c.catalog c.name = some key ∧
      prepare c.start a key c.body = some e ∧ r ∈ c.rounds ∧
      a.id ≠ key ∧ r.cutoff.state.live a.id = some a ∧ r.cutoff.state.live e.root.id = some e.root ∧
      choose e r = some (.target out.target) ∧ out.id = c.id ∧
      out.message.senderId = a.id ∧ out.message.body = c.body ∧
      out.message.kind = "agent-message" ∧ out.message.form = "relay" := by
  cases who : c.sender with
  | none => simp [Call.receipt,Call.envelope,who] at ok
  | some a =>
    cases nr : resolveName c.before a c.catalog c.name with
    | none => simp [Call.receipt,Call.envelope,who,nr] at ok
    | some key =>
      cases prep : prepare c.start a key c.body with
      | none => simp [Call.receipt,Call.envelope,who,nr,prep] at ok
      | some e =>
        simp [Call.receipt,Call.envelope,who,nr,prep] at ok
        obtain ⟨author,_,_,other,sid,body,kind,form,_,_⟩ := prepared_origin prep
        obtain ⟨id,msg,r,mem,choice,_,live,root⟩ := send_origin _ _ _ _ ok
        exact ⟨a,key,e,r,rfl,nr,prep,mem,other,by simpa [author] using live,root,choice,id,
          by simp [msg,sid],by simp [msg,body],by simp [msg,kind],by simp [msg,form]⟩

/-- Restrict to paths reaching onAccepted. A failed later hook may still
    leave an inbox row without a callback; this definition does not enumerate
    unacknowledged publications. The session carrier is the selected Agent. -/
def acknowledgedRow (c : Call) (turn next : List String) (phase : String) (aborted : Bool) (seq : Nat) := do
  let out ← c.receipt
  let pos ← PromptCheckpoint.insertion turn next true phase aborted seq ⟨out.id,out.message.kind,none⟩
  return (out,pos)

theorem acknowledged_row_origin (c : Call) (turn next : List String) (phase : String) (aborted : Bool)
    (seq : Nat) (out : Receipt) (pos : PromptCheckpoint.Insertion)
    (ok : acknowledgedRow c turn next phase aborted seq = some (out,pos)) :
    (turn ++ next).Nodup ∧ c.id ∉ turn ++ next ∧ pos.event.seq = seq ∧
      pos.event.tag = "agent/inbox/spliced" ∧ pos.event.inserted = [⟨c.id,"agent-message",none⟩] ∧
      pos.target = (if phase = "idle" ∨ aborted = false then "next-step" else "next-turn") ∧
      ∃ a key e r, c.sender = some a ∧ resolveName c.before a c.catalog c.name = some key ∧
        r ∈ c.rounds ∧ choose e r = some (.target out.target) ∧
        r.cutoff.state.live a.id = some a ∧ out.message.senderId = a.id ∧ out.message.body = c.body := by
  obtain ⟨receipt,got,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨inserted,placed,pair⟩ := Option.bind_eq_some_iff.mp rest
  simp at pair
  obtain ⟨rfl,rfl⟩ := pair
  obtain ⟨a,key,e,r,sender,resolved,_,mem,_,live,_,selected,id,sid,body,kind,_⟩ := relay_receipt_origin _ _ got
  have pending := (PromptCheckpoint.insertion_iff ..).mp (Option.isSome_iff_exists.mpr ⟨_,placed⟩)
  obtain ⟨num,tag,fields,lane,_⟩ := PromptCheckpoint.inserted_evidence _ _ _ _ _ _ _ _ placed
  exact ⟨pending.1,by simpa [id] using pending.2,num,tag,by simpa [id,kind] using fields,
    by simpa using lane,a,key,e,r,sender,resolved,mem,selected,live,sid,body⟩

inductive Input
  | tool (call : Call)
  | claim
  | journal (kind : String)

def interpret : Input → Option Event
  | .tool c => c.envelope.map (fun e => .submit e c.id c.rounds)
  | .claim => some .claim
  | .journal k => some (.journal k)

theorem notice_origin (epoch : Agent × Nat) (inputs : List Input)
    (omits : remember epoch (inputs.filterMap interpret) = true) :
    ∃ c e key act out, Input.tool c ∈ inputs ∧ c.sender = some epoch.1 ∧
      resolveName c.before epoch.1 c.catalog c.name = some key ∧
      c.start.state.resident epoch.1.id = some act ∧ c.start.activationRef epoch.1.id = epoch.2 ∧
      act.ancestors.getLast? = some key ∧ send e c.id c.rounds = some out ∧
      out.message.senderId = epoch.1.id ∧ out.message.body = c.body ∧
      out.message.kind = "agent-message" ∧ out.message.form = "relay" ∧
      ∃ r ∈ c.rounds, choose e r = some (.target out.target) ∧
        r.cutoff.state.live epoch.1.id = some epoch.1 := by
  obtain ⟨pre,e,id,rs,post,history,stamp,direct,delivered,_⟩ := (last_parent_delivery ..).mp omits
  have member : Event.submit e id rs ∈ inputs.filterMap interpret := by simp [history]
  obtain ⟨raw,mem,val⟩ := List.mem_filterMap.mp member
  cases raw with
  | claim | journal => simp [interpret] at val
  | tool c =>
    cases caller : c.sender with
    | none => simp [interpret,Call.envelope,caller] at val
    | some a =>
      cases key : resolveName c.before a c.catalog c.name with
      | none => simp [interpret,Call.envelope,caller,key] at val
      | some k =>
        cases prep : prepare c.start a k c.body with
        | none => simp [interpret,Call.envelope,caller,key,prep] at val
        | some created =>
          simp [interpret,Call.envelope,caller,key,prep] at val
          obtain ⟨rfl,rfl,rfl⟩ := val
          obtain ⟨who,_,cap,_,sid,body,kind,form,_,branch⟩ := prepared_origin prep
          obtain ⟨act,active,_,parent⟩ := branch.mp direct
          obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp delivered
          obtain ⟨_,msg,r,rr,choice,_,live,_⟩ := send_origin _ _ _ _ ok
          rw [← stamp]
          exact ⟨c,created,k,act,out,mem,by simpa [who] using caller,by simpa [who] using key,
            by simpa [who] using active,by simp [who,cap],parent,ok,by simp [msg,sid,who],
            by simp [msg,body],by simp [msg,kind],by simp [msg,form],r,rr,choice,live⟩

theorem notice_publishes_closing_iff (identity : ChildSettlement.Identity) (epoch : Agent × Nat)
    (inputs : List Input) (report : ChildSettlement.Report α) (b : ChildSettlement.Block) :
    b ∈ (ChildSettlement.notice identity (remember epoch (inputs.filterMap interpret)) report).closing ↔
      ¬ (identity.localChild = true ∧ remember epoch (inputs.filterMap interpret) = true) ∧
      b ∈ report.output ∧ b.kind = "text" ∧ b.text.isEmpty = false :=
  ChildSettlement.notice_text_iff ..

end HarnessSecurity.Relay
