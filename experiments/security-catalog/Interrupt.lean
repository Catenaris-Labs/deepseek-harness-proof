import Remote
import «InterruptProgram.types»

namespace HarnessSecurity.Interrupt
open Pure

/-- Exact JS object identity is represented by an epoch in addition to the
    public session id. The local agent and external execution are distinct. -/
structure Agent where
  id : String
  epoch : Nat
  deriving DecidableEq, Repr

inductive Execution
  | localAgent (agent : Agent)
  | external (controller : Nat)
  deriving DecidableEq, Repr

structure Activation where
  execution : Execution
  root : Agent
  ancestors : List String
  closing : Bool

structure Session where
  origin : String
  identitySeq : Option Nat
  inherited : Nat
  length : Nat

structure State where
  live : String → Option Agent
  resident : String → Option Activation
  session : Agent → Session

def localAgent : Execution → Option Agent | .localAgent a => some a | .external _ => none

def delegated (s : Session) := ciDelegated s.origin s.identitySeq.isSome
  (s.identitySeq.any (fun seq => ciOwn seq s.inherited s.length))

def rootOf (s : State) (a : Agent) : Option Agent :=
  if s.live a.id ≠ some a then none else
  match s.resident a.id with
  | some r =>
    if ciResident true (decide (localAgent r.execution = some a)) (decide (s.live r.root.id = some r.root))
    then some r.root else none
  | none => if ciUnowned (delegated (s.session a)) false then none else some a

theorem exact_root (s : State) (a root : Agent) :
    rootOf s a = some root ↔ s.live a.id = some a ∧
      ((s.resident a.id = none ∧ delegated (s.session a) = false ∧ root = a) ∨
      ∃ r, s.resident a.id = some r ∧ localAgent r.execution = some a ∧
        s.live r.root.id = some r.root ∧ root = r.root) := by
  cases r : s.resident a.id with
  | none => by_cases live : s.live a.id = some a <;>
      cases flag : delegated (s.session a) <;> simp [rootOf,r,live,flag,ciUnowned]; grind
  | some act => by_cases live : s.live a.id = some a <;>
      by_cases same : localAgent act.execution = some a <;>
      by_cases owner : s.live act.root.id = some act.root <;> simp [rootOf,r,live,same,owner,ciResident]; grind

structure Entry where
  id : String
  name : Option String
  mode : String

/-- A failed or cancelled observation has no returned list, and is distinct
    from a successful catalog with no matching name. Each read can see a
    different generation, even when the same session id is visited twice. -/
abbrev Catalog := Nat → String → Option (List Entry)

def segment (s : String) :=
  let lower := fun c : Char => 'a' ≤ c && c ≤ 'z'
  match s.toList with
  | [] => false
  | c :: cs => lower c && cs.length ≤ 31 && cs.all (fun x => lower x || ('0' ≤ x && x ≤ '9') || x == '-') && s != ciLead

def walk (read : Catalog) (current : String) (index : Nat) : List String → Option (Option String)
  | [] => some (some current)
  | n :: ns => do
    let entries ← read index current
    let some child := entries.find? (fun e => decide (e.name = some n)) | return none
    if ciNonlocal index (index+1+ns.length) child.mode then return none
    walk read child.id (index+1) ns

def resolveName (s : State) (caller : Agent) (read : Catalog) (name : String) : Option String := do
  let root ← rootOf s caller
  if name = ciLead then return root.id
  let parts := name.splitOn "/"
  let answer ← if parts.all segment then walk read root.id 0 parts else some none
  match answer with
  | some id => some id
  | none => if name.contains '/' then none else some name

/-- Pin the full target execution (not only its address) and local keepInbox
    flag. External disposal is initiated after the abort if that call returns. -/
inductive Effect
  | cancel (target : Agent) (reason : String) (keepInbox : Bool)
  | abortDispose (controller : Nat) (reason : String)
  deriving DecidableEq, Repr

def request (r : Activation) (user : Bool) : Effect :=
  match r.execution with
  | .localAgent a => .cancel a (interruptReason user) true
  | .external controller => .abortDispose controller (interruptReason user)

/-- Outer none is a rejection. Some none is a normally accepted no-op. -/
abbrev Outcome := Option (Option Effect)

def deliver (r : Activation) (user : Bool) : Outcome :=
  some (if r.closing then none else some (request r user))

def ancestor (s : State) (a : Agent) (target : String) : Outcome := do
  guard (s.live a.id = some a ∧ a.id ≠ target)
  let some r := s.resident target | return none
  let root ← rootOf s a
  guard (!ciForbidden true (decide (root ≠ r.root)) (r.ancestors.contains a.id))
  deliver r false

theorem manager_signal_iff (s : State) (a : Agent) (target : String) (effect : Effect) :
    ancestor s a target = some (some effect) ↔
    s.live a.id = some a ∧ a.id ≠ target ∧
    ∃ r, s.resident target = some r ∧ rootOf s a = some r.root ∧ a.id ∈ r.ancestors ∧
      r.closing = false ∧ effect = request r false := by
  by_cases first : s.live a.id = some a ∧ a.id ≠ target
  · obtain ⟨live,other⟩ := first
    cases act : s.resident target with
    | none => simp [ancestor,live,other,act]
    | some r =>
      cases own : rootOf s a with
      | none => simp [ancestor,live,other,act,own]
      | some root =>
        by_cases eq : root = r.root <;> by_cases member : a.id ∈ r.ancestors <;>
          cases closing : r.closing <;> simp [ancestor,deliver,live,other,act,own,ciForbidden,eq,member,closing]; grind
  · simp [ancestor,first]
    tauto

def tool (caller : Option Agent) (before : State) (after : Option State) (read : Catalog) (name : String) : Outcome := do
  let a ← caller
  let target ← resolveName before a read name
  let some s := after | return none
  ancestor s a target

inductive StockProfile | base | standard | cordis | ptc

def StockProfile.key : StockProfile → String
  | .base => "base" | .standard => "standard" | .cordis => "cordis" | .ptc => "ptc"

theorem stock_interrupt_unregistered (p : StockProfile) :
    ciRegistered (ciStockDisabled p.key) = false := by
  cases p <;> decide

theorem tool_signal_iff (caller : Option Agent) (before : State) (after : Option State)
    (read : Catalog) (name : String) (e : Effect) :
    tool caller before after read name = some (some e) ↔
      ∃ a s target r, caller = some a ∧ after = some s ∧ resolveName before a read name = some target ∧
        s.live a.id = some a ∧ a.id ≠ target ∧ s.resident target = some r ∧
        rootOf s a = some r.root ∧ a.id ∈ r.ancestors ∧ r.closing = false ∧ e = request r false := by
  cases caller with
  | none => simp [tool]
  | some a =>
    cases nr : resolveName before a read name <;> cases after <;> simp [tool,nr,manager_signal_iff]

theorem stale_after_lookup (before after : State) (a : Agent) (read : Catalog) (name : String)
    (stale : after.live a.id ≠ some a) : tool (some a) before (some after) read name = none := by
  cases nr : resolveName before a read name <;> simp [tool,nr,ancestor,stale]

/-- A successful fresh creation captures the creator's runtime root and
    appends its public id to the previously captured ancestry. -/
def freshLineage (s : State) (creator : Agent) : Option (Agent × List String) := do
  let root ← rootOf s creator
  return (root,((s.resident creator.id).map Activation.ancestors).getD [] ++ [creator.id])

theorem fresh_lineage_origin (s : State) (creator root : Agent) (ids : List String)
    (made : freshLineage s creator = some (root,ids)) :
    s.live creator.id = some creator ∧
      ((root = creator ∧ s.resident creator.id = none ∧ ids = [creator.id]) ∨
      ∃ r, s.resident creator.id = some r ∧ r.root = root ∧ localAgent r.execution = some creator ∧
        ids = r.ancestors ++ [creator.id]) := by
  obtain ⟨owner,found,pair⟩ := Option.bind_eq_some_iff.mp made
  simp at pair
  obtain ⟨rfl,eq⟩ := pair
  obtain ⟨live,facts⟩ := (exact_root ..).mp found
  refine ⟨live,?_⟩
  rcases facts with ⟨missing,_,same⟩ | ⟨r,mem,agent,_,same⟩
  · exact Or.inl ⟨same,missing,by simpa [missing] using eq.symm⟩
  · exact Or.inr ⟨r,mem,same.symm,agent,by simpa [mem] using eq.symm⟩

structure Observation where
  id : String
  parent : Option String
  identity : Option Nat
  inherited : Nat
  catalog : List String

structure Edge where
  child : Observation
  parentId : String
  observed : Observation

def Edge.checked (e : Edge) : Prop :=
  e.child.parent = some e.parentId ∧ (∃ seq, e.child.identity = some seq ∧ e.child.inherited ≤ seq) ∧
  e.child.id ∈ e.observed.catalog

/-- The restoration call supplies the exact live root. Iterate through the
    finite sequence of completed query observations. Exhaustion represents
    no further completed read. Entries are kept nearest-first in this trace;
    the manager prepends each parent to its returned ancestor array. -/
abbrev Read := String → Option Observation

def creationPath (root : String) (seen : List String) (child : Observation) :
    List Read → Option (List Edge)
  | [] => none
  | read :: rest => do
    guard (!ciEnd child.parent.isNone child.identity.isNone (child.identity.getD 0) child.inherited)
    let parent ← child.parent
    guard (parent ∉ seen)
    let observed ← read parent
    guard (child.id ∈ observed.catalog)
    let edge : Edge := ⟨child,parent,observed⟩
    if parent = root then return [edge]
    return edge :: (← creationPath root (parent :: seen) observed rest)

/-- At every edge the query is keyed by the declared parent. The returned
    observation becomes the child input for the next edge; the terminal
    read names the requested root. No assumption of a global catalog snapshot. -/
inductive ReadChain (root : String) : Observation → List Read → List Edge → Prop where
  | finish {c p read rest} (got : read root = some p) :
      ReadChain root c (read :: rest) [⟨c,root,p⟩]
  | next {c p parent read rest tail} (got : read parent = some p) (more : ReadChain root p rest tail) :
      ReadChain root c (read :: rest) (⟨c,parent,p⟩ :: tail)

theorem creation_evidence (root : String) (seen : List String) (child : Observation) (reads : List Read)
    (edges : List Edge) (ok : creationPath root seen child reads = some edges) :
    ReadChain root child reads edges ∧ (edges.map Edge.parentId).getLast? = some root ∧ (edges.map Edge.parentId).Nodup ∧
    ∀ e ∈ edges, e.checked ∧ e.parentId ∉ seen := by
  induction reads generalizing child seen edges with
  | nil => simp [creationPath] at ok
  | cons read rest ih =>
    cases par : child.parent with
    | none => simp [creationPath,par,ciEnd] at ok
    | some parent =>
      cases seq : child.identity with
      | none => simp [creationPath,par,seq,ciEnd] at ok
      | some n =>
        by_cases age : child.inherited ≤ n
        · by_cases seenBefore : parent ∈ seen
          · simp [creationPath,par,seq,age,ciEnd,seenBefore] at ok
          · cases obs : read parent with
            | none => simp [creationPath,par,seq,age,ciEnd,seenBefore,obs] at ok
            | some observation =>
              by_cases entry : child.id ∈ observation.catalog
              · let edge : Edge := ⟨child,parent,observation⟩
                have check : edge.checked := ⟨par,⟨n,seq,age⟩,entry⟩
                by_cases terminal : parent = root
                · subst parent
                  simp [creationPath,par,seq,age,ciEnd,seenBefore,obs,entry] at ok
                  subst edges
                  exact ⟨.finish obs,rfl,by simp,by simpa using And.intro check seenBefore⟩
                · cases more : creationPath root (parent :: seen) observation rest with
                  | none => simp [creationPath,par,seq,age,ciEnd,seenBefore,obs,entry,terminal,more] at ok
                  | some tail =>
                    simp [creationPath,par,seq,age,ciEnd,seenBefore,obs,entry,terminal,more] at ok
                    subst edges
                    obtain ⟨chain,last,unique,valid⟩ := ih _ _ _ more
                    have fresh : parent ∉ tail.map Edge.parentId := by
                      intro member
                      obtain ⟨e,mem,eq⟩ := List.mem_map.mp member
                      exact (valid e mem).2 (by simp [eq])
                    refine ⟨.next obs chain,?_,by simpa using And.intro fresh unique,?_⟩
                    · cases tail with
                      | nil => simp at last
                      | cons _ _ => exact last
                    · intro e mem
                      rcases List.mem_cons.mp mem with rfl | later
                      · exact ⟨check,seenBefore⟩
                      · obtain ⟨test,unused⟩ := valid e later
                        exact ⟨test,fun old => unused (List.mem_cons_of_mem _ old)⟩
              · simp [creationPath,par,seq,age,ciEnd,seenBefore,obs,entry] at ok
        · simp [creationPath,par,seq,ciEnd,age] at ok

def restored (root : Agent) (exec : Execution) (child : Observation) (reads : List Read) : Option Activation := do
  let edges ← creationPath root.id [child.id] child reads
  return ⟨exec,root,(edges.map Edge.parentId).reverse,false⟩

theorem restored_interrupt_origin (s : State) (caller root : Agent) (target : String) (exec : Execution)
    (child : Observation) (reads : List Read) (active : Activation) (effect : Effect)
    (made : restored root exec child reads = some active) (resident : s.resident target = some active)
    (signal : ancestor s caller target = some (some effect)) :
    s.live caller.id = some caller ∧ caller.id ≠ target ∧ rootOf s caller = some root ∧
      ∃ edges e, creationPath root.id [child.id] child reads = some edges ∧ e ∈ edges ∧
        e.parentId = caller.id ∧ e.checked ∧ ReadChain root.id child reads edges ∧ (edges.map Edge.parentId).Nodup := by
  obtain ⟨edges,path,obj⟩ := Option.bind_eq_some_iff.mp made
  simp at obj
  subst active
  obtain ⟨live,other,r,lookup,owns,inChain,_,_⟩ := (manager_signal_iff ..).mp signal
  rw [resident] at lookup
  cases lookup
  obtain ⟨chain,_,unique,valid⟩ := creation_evidence _ _ _ _ _ path
  obtain ⟨e,mem,member⟩ := List.mem_map.mp (List.mem_reverse.mp inChain)
  exact ⟨live,other,owns,edges,e,path,mem,member,(valid e mem).1,chain,unique⟩

/-- The original service's user face is authorized by the Gateway, then
    validates a nonempty child id. Absence of the manager or resident is an
    accepted no-op. Returned results describe normally returning callbacks. -/
def userInterrupt (manager : Option State) (id : String) : Outcome := do
  guard (!id.isEmpty)
  let some s := manager | return none
  let some r := s.resident id | return none
  deliver r true

def web (owner : Bool) (policy : Bool) (snap : Remote.Snapshot) (manager : Option State) (target : String) :=
  if Remote.gate owner "subagents/interruptByUser" [("session",some [some target])] policy snap
  then userInterrupt manager target else none

/-- A successful response with no dispatched effect has exactly these causes. -/
theorem web_accepted_no_effect (owner policy : Bool) (snap : Remote.Snapshot)
    (manager : Option State) (id : String) :
    web owner policy snap manager id = some none ↔
      Remote.gate owner "subagents/interruptByUser" [("session",some [some id])] policy snap = true ∧
      id ≠ "" ∧ (manager = none ∨ ∃ s, manager = some s ∧
        (s.resident id = none ∨ ∃ r, s.resident id = some r ∧ r.closing = true)) := by
  by_cases admission : Remote.gate owner "subagents/interruptByUser" [("session",some [some id])] policy snap = true
  · by_cases empty : id = ""
    · subst id; simp [web,admission,userInterrupt]
    · cases manager with
      | none => simp [web,admission,userInterrupt,empty]
      | some s => cases act : s.resident id with
        | none => simp [web,admission,userInterrupt,empty,act]
        | some r => cases close : r.closing <;> simp [web,admission,userInterrupt,empty,act,deliver,close]
  · simp [web,admission]

theorem web_signal_iff (owner policy : Bool) (snap : Remote.Snapshot) (manager : Option State)
    (target : String) (effect : Effect) :
    web owner policy snap manager target = some (some effect) ↔
      target ≠ "" ∧ (owner = true ∨ (policy = true ∧ Remote.permittedAt snap "subagents/interruptByUser" 0 (Remote.session target))) ∧
      ∃ s r, manager = some s ∧ s.resident target = some r ∧ r.closing = false ∧ effect = request r true := by
  by_cases empty : target = ""
  · subst target
    simp [web,userInterrupt]
  · have resources : Remote.callResources [("session",some [some target])] = some [Remote.session target] := by
      simp [Remote.callResources,Remote.collectGroups,Remote.session,empty]
    have gate : Remote.gate owner "subagents/interruptByUser" [("session",some [some target])] policy snap = true ↔
        owner = true ∨ (policy = true ∧ Remote.permittedAt snap "subagents/interruptByUser" 0 (Remote.session target)) := by
      have singleton : (∀ (i : Nat) (r : Remote.Resource), [Remote.session target][i]? = some r →
          Remote.permittedAt snap "subagents/interruptByUser" i r) ↔
          Remote.permittedAt snap "subagents/interruptByUser" 0 (Remote.session target) := by
        constructor
        · exact fun ok => ok 0 _ rfl
        · intro ok i r atIndex
          cases i <;> simp_all
      rw [Remote.gateway_iff]; simp [resources,singleton]
    unfold web
    split <;> rename_i admission
    · have pass := gate.mp admission
      cases manager with
      | none => simp [userInterrupt,empty]
      | some s => cases ac : s.resident target with
        | none => simp [userInterrupt,empty,ac]
        | some r => cases close : r.closing <;> simp [userInterrupt,empty,ac,deliver,close,pass]; grind
    · simp_all

end HarnessSecurity.Interrupt
