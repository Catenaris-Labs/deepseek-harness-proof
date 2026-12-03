import DescriptorRegistry
import «GatewayApplyProgram.types»

namespace HarnessSecurity.GatewayApply
open Lean HttpRouting Pure

/-- Natural numbers stand for reference identities of host objects and functions. -/
inductive Arg where
  | missing
  | json (value : Json)
  | resolved (ref : Nat)
  | signal (ref : Nat)
  deriving Inhabited

structure Lookup where
  key : String
  wire : String
  mode : String
  typeId : Nat
  decode : Option Json → Option (Option Json)

structure Definition where
  params : List Param
  service : String
  namespaceName : String
  methodName : String
  implementation : Option String
  stream : Bool
  cancellation : Bool
  context : Option Lookup
  lookup : Param → Option Lookup

def Definition.schema (d : Definition) : HttpRouting.Descriptor :=
  ⟨d.namespaceName ++ "/" ++ d.methodName,d.context.map Lookup.wire,d.params⟩

structure Request where
  peer : Peer
  endpoint : String
  raw : Json

structure Selection where
  request : Request
  definition : Definition
  values : Entries

def checked (d : Definition) (x : Access) (v : Entries) : Checked :=
  ⟨d.schema.action,v,x.resources d.schema v⟩

def allowed (t : Tables) (x : Access) (p : Peer) (c : Checked) :=
  Remote.gate (t.role p == "owner") c.action c.groups (x.available p c) (x.bindings p c)

def admit (s : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (t : Tables) (x : Access) (r : Request) : Option Selection := do
  guard (x.liveAtPrepare r.peer)
  let d ← DescriptorRegistry.resolve s src r.endpoint
  let v ← validate d.schema r.raw
  guard (allowed t x r.peer (checked d x v))
  return ⟨r,d,v⟩

structure Provider where
  wire : String
  typeId : Nat
  resolve : Option Json → Option Nat

def resolveLookup (providers : String → Option Provider) (l : Lookup) (raw : Option Json) : Option Nat := do
  let p ← providers l.key
  guard (!gaBadProvider (p.wire != l.wire) l.mode (p.typeId != l.typeId))
  let id ← l.decode raw
  p.resolve id

structure Binding where
  object : Bool
  sameOriginal : Bool
  service : String
  namespaceIsText : Bool
  namespaceName : String

structure Host where
  root : Nat
  contexts : String → Option Provider
  providers : String → Option Provider
  binding : Nat → String → Option Binding
  signal : Request → Bool → Nat
  /-- Context.extend({invocation}).get(service) and Reflect.get of a callable.
      Both may fail; the rebound service view is sampled after parameters settle. -/
  view : Nat → String → Request → Nat → Option Nat
  callable : Nat → String → Option Nat

def receiverContext (h : Host) (s : Selection) :=
  match s.definition.context with
  | none => some h.root
  | some l => resolveLookup h.contexts l ((valueAt s.values l.wire).join)

def parameter (h : Host) (s : Selection) (p : Param) : Option Arg := do
  match valueAt s.values p.wire with
  | none => return .missing
  | some value =>
    if p.source = "json" then return (value.map Arg.json).getD .missing
    let l ← s.definition.lookup p
    let decode := fun input => match input with
      | some json => p.decode json
      | none => l.decode none
    let object ← resolveLookup h.providers {l with wire := p.wire,mode := p.mode,decode := decode} value
    return .resolved object

def compatible (b : Binding) (d : Definition) :=
  !gaBadBinding b.object b.sameOriginal b.service d.service b.namespaceIsText b.namespaceName d.namespaceName

structure Prepared where
  request : Request
  service : String
  stream : Bool
  member : String
  receiver : Nat
  methodRef : Nat
  args : List Arg
  signal : Nat

def packet (q : Selection) (v m sig : Nat) (args : List Arg) : Prepared :=
  let d := q.definition
  ⟨q.request,d.service,d.stream,d.implementation.getD d.methodName,v,m,
   args ++ (if d.cancellation then [.signal sig] else []),sig⟩

def prepare (h : Host) (s : Selection) : Option Prepared := do
  let d := s.definition
  let ctx ← receiverContext h s
  let b ← h.binding ctx d.service
  guard (compatible b d)
  let args ← d.schema.params.mapM (parameter h s)
  let sig := h.signal s.request d.stream
  let v ← h.view ctx d.service s.request sig
  let m ← h.callable v (d.implementation.getD d.methodName)
  return packet s v m sig args

def enter (viaStream : Bool) (p : Prepared) : Option Prepared :=
  if (if viaStream then gaRejectStream p.stream else gaRejectUnary p.stream) then none else some p

def invocation (reg : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (t : Tables) (x : Access) (r : Request) (h : Host) (viaStream : Bool) := do
  let s ← admit reg src t x r
  let p ← prepare h s
  enter viaStream p

theorem admit_iff (reg : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (t : Tables) (x : Access) (r : Request) (s : Selection) :
    admit reg src t x r = some s ↔ x.liveAtPrepare r.peer = true ∧
      ∃ d v, DescriptorRegistry.resolve reg src r.endpoint = some d ∧ validate d.schema r.raw = some v ∧
        allowed t x r.peer (checked d x v) = true ∧ s = ⟨r,d,v⟩ := by
  simp [admit,Option.bind_eq_some_iff,guard]
  grind

theorem binding_iff (b : Binding) (d : Definition) :
    compatible b d = true ↔ b.object = true ∧ b.sameOriginal = true ∧ b.service = d.service ∧
      b.namespaceIsText = true ∧ b.namespaceName = d.namespaceName := by simp [compatible,gaBadBinding]

theorem lookup_iff (ps : String → Option Provider) (l : Lookup) (raw : Option Json) (ref : Nat) :
    resolveLookup ps l raw = some ref ↔ ∃ p, ps l.key = some p ∧ p.wire = l.wire ∧
      (l.mode = "strict" → p.typeId = l.typeId) ∧ ∃ id, l.decode raw = some id ∧ p.resolve id = some ref := by
  cases hp : ps l.key with
  | none => simp [resolveLookup,hp]
  | some p =>
    by_cases hw : p.wire = l.wire <;> by_cases hm : l.mode = "strict" <;> by_cases ht : p.typeId = l.typeId <;>
      simp [resolveLookup,hp,gaBadProvider,hw,hm,ht,Option.bind_eq_some_iff]

theorem prepare_iff (h : Host) (s : Selection) (p : Prepared) :
    prepare h s = some p ↔ ∃ ctx b, receiverContext h s = some ctx ∧ h.binding ctx s.definition.service = some b ∧
      compatible b s.definition = true ∧ ∃ args v m,
        s.definition.schema.params.mapM (parameter h s) = some args ∧
        h.view ctx s.definition.service s.request (h.signal s.request s.definition.stream) = some v ∧
        h.callable v (s.definition.implementation.getD s.definition.methodName) = some m ∧
        p = packet s v m (h.signal s.request s.definition.stream) args := by
  simp [prepare,Option.bind_eq_some_iff,guard]
  grind

theorem entry_iff (via : Bool) (p result : Prepared) :
    enter via p = some result ↔ via = p.stream ∧ result = p := by
  cases via <;> cases hs : p.stream <;> simp [enter,hs,gaRejectStream,gaRejectUnary] <;> exact eq_comm

theorem invocation_iff (reg : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (t : Tables) (x : Access) (r : Request) (h : Host) (via : Bool) (out : Prepared) :
    invocation reg src t x r h via = some out ↔
      ∃ s, admit reg src t x r = some s ∧ prepare h s = some out ∧ via = out.stream := by
  simp [invocation,Option.bind_eq_some_iff,entry_iff]

theorem body_authorized (reg : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (t : Tables) (x : Access) (r : Request) (h : Host) (via : Bool) (out : Prepared)
    (ran : invocation reg src t x r h via = some out) :
    x.liveAtPrepare r.peer = true ∧ ∃ d v,
      DescriptorRegistry.resolve reg src r.endpoint = some d ∧ validate d.schema r.raw = some v ∧
      prepare h ⟨r,d,v⟩ = some out ∧ via = out.stream ∧
      (t.role r.peer = "owner" ∨ ∃ rs, Remote.callResources (checked d x v).groups = some rs ∧
        (d.schema.action = "remoteAccess/follow" ∨ (x.available r.peer (checked d x v) = true ∧
          ∀ i resource, rs[i]? = some resource → Remote.permittedAt (x.bindings r.peer (checked d x v)) d.schema.action i resource))) := by
  obtain ⟨s,hs,p,hp,he⟩ := (by simpa [invocation,Option.bind_eq_some_iff] using ran :
    ∃ s, admit reg src t x r = some s ∧ ∃ p, prepare h s = some p ∧ enter via p = some out)
  obtain ⟨live,d,v,hd,hv,gate,rfl⟩ := (admit_iff ..).1 hs
  obtain ⟨mode,rfl⟩ := (entry_iff ..).1 he
  refine ⟨live,d,v,hd,hv,hp,mode,?_⟩
  simpa [allowed,checked] using (Remote.gateway_iff ..).1 gate

private theorem map_positions (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, f x = some y ∧ ys[i]? = some y := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at ok
    cases ok
    simp
  | cons x xs ih =>
    cases head : f x with
    | none => simp [List.mapM_cons,head] at ok
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons,head,tail] at ok
      | some rest =>
        simp [List.mapM_cons,head,tail] at ok
        subst ys
        obtain ⟨len,pos⟩ := ih rest tail
        refine ⟨by simp [len],?_⟩
        intro i a h
        cases i with
        | zero => simp at h; subst a; exact ⟨y,head,rfl⟩
        | succ j => exact pos j a (by simpa using h)

theorem applied_arguments (h : Host) (s : Selection) (p : Prepared)
    (ready : prepare h s = some p) :
    p.request = s.request ∧ p.service = s.definition.service ∧
    p.member = s.definition.implementation.getD s.definition.methodName ∧
    p.args.length = s.definition.schema.params.length + (if s.definition.cancellation then 1 else 0) ∧
    (∀ (i : Nat) (param : Param), s.definition.schema.params[i]? = some param →
      ∃ value, parameter h s param = some value ∧ p.args[i]? = some value) ∧
    (s.definition.cancellation = true → p.args[s.definition.schema.params.length]? = some (.signal p.signal)) := by
  obtain ⟨_,_,_,_,_,args,v,m,hm,_,_,rfl⟩ := (prepare_iff ..).1 ready
  obtain ⟨len,pos⟩ := map_positions _ _ _ hm
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · cases hc : s.definition.cancellation <;> simp [packet,hc,len]
  · intro i a ha
    obtain ⟨value,eq,slot⟩ := pos i a ha
    refine ⟨value,eq,?_⟩
    change (args ++ _)[i]? = some value
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
    exact slot
  · intro hc
    simp [packet,hc,len]

theorem withdrawn_no_body (reg : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (t : Tables) (x : Access) (r : Request) (h : Host) (via : Bool)
    (absent : reg.entries r.endpoint = none) (seen : reg.seen r.endpoint = true) :
    invocation reg src t x r h via = none := by
  cases live : x.liveAtPrepare r.peer <;>
    simp [invocation,admit,live,DescriptorRegistry.withdrawn_descriptor reg src r.endpoint absent seen]

end HarnessSecurity.GatewayApply
