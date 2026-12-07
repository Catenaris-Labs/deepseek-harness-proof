import PiRegistryCoverage
import PiToolSearchAuthority
import PiSearchGrantSource

namespace HarnessSecurity.PiSearchGrant
open PiInvocation PiStockSession PiPendingTools PiToolSearchAuthority

/-- One occurrence of the bundled extension in runtime registration order. -/
structure Registration where
  earlier : List Tool
  definition : Nat
  schema : Nat
  later : List Tool

def Registration.tool (r : Registration) : Tool := ⟨PiSearchGrantSource.toolName,r.definition,r.schema⟩
def Registration.extra (r : Registration) := r.earlier ++ r.tool :: r.later

/-- The JS receiver of the bound setter and the identity of its agent.state.
    The requested list is from the search snapshot. At the store the receiver
    checks its *current* registry and current active order again. -/
structure Receiver where
  session : Nat
  agentState : Nat
  current : Live

structure Query where
  nonblank : Bool
  validLimit : Bool
  limit : Nat
  keep : String → Bool
  before : String → String → Bool

structure Store where
  session : Nat
  agentState : Nat
  tools : List Tool
  deriving DecidableEq, Repr

def hits (x : Live) (q : Query) := rankedNames x q.keep q.before q.limit

def requested (x : Live) (q : Query) := PiSearchGrantSource.request (names x.state) (hits x q)

def delivered (r : Receiver) (xs : List String) : Store :=
  ⟨r.session,r.agentState,selected r.current.catalog r.current.state xs⟩

/-- Normal completion up to the assignment only. Prompt rebuild or result
    formatting can subsequently throw without undoing this store. -/
structure Path where
  apiReady : Bool
  ranked : Bool
  setterBound : Bool
  reachedStore : Bool

def body (r : Receiver) (x : Live) (q : Query) (path : Path) : Option Store :=
  if q.nonblank && q.validLimit && path.apiReady && path.ranked &&
     !(hits x q).isEmpty && path.setterBound && path.reachedStore then some (delivered r (requested x q))
  else none

theorem body_iff (r : Receiver) (x : Live) (q : Query) (p : Path) (w : Store) :
    body r x q p = some w ↔ q.nonblank = true ∧ q.validLimit = true ∧ p.apiReady = true ∧
      p.ranked = true ∧ hits x q ≠ [] ∧ p.setterBound = true ∧ p.reachedStore = true ∧
      w = delivered r (requested x q) := by
  simp [body, eq_comm (a := w),and_assoc]

def dispatch (cfg : Config) (s : Session) (r : Registration) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool)
    (dest : Receiver) (x : Live) (fields : Nat → Query) (p : Path) : Option Store := do
  let (route,tools) := PiStockRead.sourceTools cfg (base s ++ r.extra) o
  let e ← enter route tools c g codec ready
  guard (e.tool.name == r.tool.name && (r.later.reverse.find? (fun t => t.name == r.tool.name)).isNone)
  body dest x (fields e.args) p

theorem invocation_store (cfg : Config) (s : Session) (r : Registration) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (dest : Receiver) (x : Live) (fields : Nat → Query) (p : Path) (w : Store)
    (sent : dispatch cfg s r o c g codec ready dest x fields p = some w) :
    ∃ e, (observe cfg s r.extra o c g codec ready h).entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s r.extra o c g codec e r.tool ∧
      hits x (fields e.args) ≠ [] ∧ w = delivered dest (requested x (fields e.args)) := by
  obtain ⟨e,entered,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨_,guarded,hit⟩ := Option.bind_eq_some_iff.mp rest
  have original : e.tool.name = r.tool.name ∧ r.later.reverse.find? (fun t => t.name == r.tool.name) = none := by
    simpa [guard] using guarded
  have observed := (observed_entry cfg s r.extra o c g codec ready h).trans entered
  obtain ⟨reg,perm,id,args,veto⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ observed
  obtain ⟨allowed,name,_⟩ := (registered_iff ..).mp reg
  have named := name.symm.trans original.1
  have visible := allowed
  rw [named] at visible reg
  simp only [registry_by_name,visible,↓reduceIte,Registration.extra,List.reverse_append,List.reverse_cons,
    List.find?_append,original.2,List.find?_cons,beq_self_eq_true,↓reduceIte] at reg
  have object : e.tool = r.tool := by simpa using reg.symm
  obtain ⟨_,_,_,_,nonempty,_,_,write⟩ := (body_iff ..).mp hit
  exact ⟨e,observed,⟨object,named,id,perm,object ▸ args,veto⟩,nonempty,write⟩

/-- The entire array assigned (not just the returned search hits) consists of
    current registered definitions with activation permission. A newly named
    tool must also have been a searchable candidate at ranking time. -/
theorem stored_tool (dest : Receiver) (x : Live) (q : Query) (t : Tool)
    (inArray : t ∈ (delivered dest (requested x q)).tools) :
    registry dest.current.catalog.cfg dest.current.catalog.all t.name = some t ∧
    canActivate dest.current.catalog.cfg (registry dest.current.catalog.cfg dest.current.catalog.all) t.name = true ∧
    (t.name ∈ names x.state ∨ (t.name ∈ hits x q ∧ t.name ∈ x.catalog.keys ∧
      (x.catalog.cfg.exposure t.name = "codemode" ∨ x.catalog.cfg.exposure t.name = "deferred"))) := by
  obtain ⟨key,mem,permit,reg⟩ := (model_tool_iff ..).mp inArray
  have same := ((registered_iff ..).mp reg).2.1
  subst key
  refine ⟨reg,permit,?_⟩
  rcases List.mem_append.mp mem with old | newMatch
  · exact Or.inl old
  · obtain ⟨available,_,level⟩ := receipt_source _ _ _ _ _ newMatch
    exact Or.inr ⟨newMatch,available,level⟩

theorem final_denial (cfg : Config) (s : Session) (r : Registration) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (dest : Receiver) (x : Live) (fields : Nat → Query) (p : Path)
    (installed : g.hook = true) (denied : g.blocked = true) :
    dispatch cfg s r o c g codec ready dest x fields p = none := by
  cases hit : dispatch cfg s r o c g codec ready dest x fields p with
  | none => rfl
  | some w =>
    obtain ⟨_,_,cert,_,_⟩ := invocation_store cfg s r o c g codec ready h dest x fields p w hit
    have allow := (cert.hook installed).2.2
    simp [denied] at allow

end HarnessSecurity.PiSearchGrant
