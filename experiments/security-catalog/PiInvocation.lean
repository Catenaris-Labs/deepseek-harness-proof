import Proofs
import PermissionProof
import PiToolDefaults
import «PiInvocationProgram.types»

namespace HarnessSecurity.PiInvocation
open Pure PermissionEntry

/-- Project the binding retained by wrapToolDefinition. Its execute closure
captures the definition object; changing only its description in a loadout
preserves this projection, even when Pi constructs a new wrapper object. -/
structure Tool where
  name : String
  definition : Nat
  schema : Nat
  deriving DecidableEq, Repr

structure Config where
  excluded : String → Bool
  limited : Bool
  acceptedName : String → Bool
  filterMcp : Bool
  mcp : String → Bool
  exposure : String → String

def allowed (cfg : Config) (k : String) :=
  piRegistryAllowed (cfg.excluded k) cfg.limited (cfg.acceptedName k) cfg.filterMcp (cfg.mcp k)

/-- Look up a name after Map construction and subsequent Map.set calls. -/
def registry (cfg : Config) (registrations : List Tool) (k : String) :=
  (registrations.filter fun t => allowed cfg t.name).reverse.find? (fun t => t.name == k)

private theorem firstEligible (f : String → Bool) (ts : List Tool) (k : String) :
    (ts.filter fun t => f t.name).find? (fun t => t.name == k) =
    if f k then ts.find? (fun t => t.name == k) else none := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    by_cases h : t.name = k <;> cases hk : f k <;> cases ht : f t.name <;> simp_all

theorem registry_by_name (cfg : Config) (all : List Tool) (k : String) :
    registry cfg all k = if allowed cfg k then all.reverse.find? (fun t => t.name == k) else none := by
  unfold registry
  rw [← List.filter_reverse, firstEligible]

theorem registered_iff (cfg : Config) (all : List Tool) (k : String) (t : Tool) :
    registry cfg all k = some t ↔ allowed cfg k = true ∧ t.name = k ∧
    ∃ suffix earlier, all.reverse = suffix ++ t :: earlier ∧ ∀ u ∈ suffix, u.name ≠ k := by
  unfold registry
  rw [← List.filter_reverse,firstEligible]
  cases allowed cfg k <;> simp [List.find?_eq_some_iff_append]

/-- A JavaScript Map retains the insertion order of keys when a definition is replaced. -/
def values (cfg : Config) (all : List Tool) :=
  ((all.map Tool.name).eraseDups).filterMap (registry cfg all)

private theorem reg_name {cfg : Config} {all : List Tool} {k : String} {t : Tool}
    (hit : registry cfg all k = some t) : t.name = k :=
  ((registered_iff cfg all k t).mp hit).2.1

theorem values_iff (cfg : Config) (all : List Tool) (t : Tool) :
    t ∈ values cfg all ↔ registry cfg all t.name = some t := by
  constructor
  · intro h
    obtain ⟨k, _, hit⟩ := List.mem_filterMap.mp h
    simpa only [reg_name hit] using hit
  · intro hit
    obtain ⟨_, _, suffix, earlier, shape, _⟩ := (registered_iff cfg all t.name t).mp hit
    have member : t ∈ all.reverse := by simp [shape]
    have named : t.name ∈ all.map Tool.name := List.mem_map.mpr ⟨t, List.mem_reverse.mp member, rfl⟩
    exact List.mem_filterMap.mpr ⟨t.name, by simpa using named, hit⟩

theorem values_find (cfg : Config) (all : List Tool) (k : String) :
    (values cfg all).find? (fun t => t.name == k) = registry cfg all k := by
  cases h : (values cfg all).find? (fun t => t.name == k) with
  | some t =>
    have name : t.name = k := by simpa using List.find?_some h
    simpa only [← name] using ((values_iff cfg all t).mp (List.mem_of_find?_eq_some h)).symm
  | none =>
    cases hit : registry cfg all k with
    | none => rfl
    | some t =>
      have name := reg_name hit
      have mem := (values_iff cfg all t).mpr (by simpa only [name] using hit)
      have miss := List.find?_eq_none.mp h t mem
      simp [name] at miss

def order (old requested : List String) :=
  ((old.filter fun k => requested.contains k) ++ requested.eraseDups).eraseDups

def canActivate (cfg : Config) (reg : String → Option Tool) (k : String) :=
  cfg.exposure k != "hidden" && piCanActivate cfg.limited (cfg.acceptedName k) (cfg.mcp k) (cfg.exposure k) (reg "tool_search").isSome

def loadout (cfg : Config) (reg : String → Option Tool) (old requested : List String) :=
  (order old requested).filterMap fun k => if canActivate cfg reg k then reg k else none

theorem model_tool_iff (cfg : Config) (reg : String → Option Tool) (old requested : List String) (t : Tool) :
    t ∈ loadout cfg reg old requested ↔ ∃ k ∈ requested, canActivate cfg reg k = true ∧ reg k = some t := by
  simp [loadout,order,List.mem_filterMap]
  grind

/-- For the nested entry, iteration over registry.values() and a name
lookup commute when registry keys are the contained tool names. -/
def nested (cfg : Config) (active : List String) (values : List Tool) :=
  values.filter fun t => piCallable (cfg.exposure t.name) (active.contains t.name)

theorem nested_lookup (cfg : Config) (active : List String) (values : List Tool) (k : String) :
    (nested cfg active values).find? (fun t => t.name == k) =
    if piCallable (cfg.exposure k) (active.contains k) then values.find? (fun t => t.name == k) else none := by
  exact firstEligible (fun name => piCallable (cfg.exposure name) (active.contains name)) values k

structure Call where
  name : String
  raw : Nat
  id : String
structure Gates where
  aborted : Bool
  hook : Bool
  hookReturned : Bool
  hookAbort : Bool
  blocked : Bool
  jobAbort : Bool
structure Codec where
  prepare : Tool → Nat → Option Nat
  validate : Tool → Nat → Option Nat
structure Entry where
  tool : Tool
  id : String
  args : Nat
  deriving DecidableEq

def selection (ts : List Tool) (c : Call) := ts.find? (fun t => t.name == c.name)

def gate (g : Gates) (found prepared validated : Bool) :=
  piPrepStage g.aborted found prepared validated g.hook g.hookReturned g.hookAbort g.blocked

def dispatch (route : PiRoute) (kind : String) (jobAbort : Bool) :=
  match route with
  | .serial => piSerial kind
  | .parallel => piParallel kind jobAbort
  | .direct => piDirect kind

def canStart (route : PiRoute) (late : Bool) :=
  match route with | .parallel => !late | _ => true

/-- Call and argument identity refer to their source objects. A codec
return is sampled at validation. The hook receives that same return object,
whose fields a callback can change. Callback exceptions and context-factory
failure are represented separately. -/
def schedulerAllows (g : Gates) (route : PiRoute) :=
  let stage := gate g true true true
  dispatch route (if stage = "prepared" then stage else "immediate") g.jobAbort

def enter (route : PiRoute) (ts : List Tool) (c : Call) (g : Gates) (code : Codec) (contextReady : Bool) : Option Entry := do
  let t ← selection ts c
  let raw ← code.prepare t c.raw
  let args ← code.validate t raw
  if schedulerAllows g route && contextReady then some ⟨t,c.id,args⟩ else none

theorem stage_iff (g : Gates) (found pre valid : Bool) :
    gate g found pre valid = "prepared" ↔ g.aborted = false ∧ found = true ∧ pre = true ∧ valid = true ∧
    (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) := by
  unfold gate piPrepStage
  split_ifs <;> simp_all

theorem enter_iff (route : PiRoute) (ts : List Tool) (c : Call) (g : Gates) (code : Codec)
    (ctx : Bool) (e : Entry) : enter route ts c g code ctx = some e ↔
    selection ts c = some e.tool ∧ (∃ raw, code.prepare e.tool c.raw = some raw ∧
      code.validate e.tool raw = some e.args) ∧ e.id = c.id ∧ g.aborted = false ∧
    (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
    canStart route g.jobAbort = true ∧ ctx = true := by
  have pass : schedulerAllows g route = true ↔
      gate g true true true = "prepared" ∧ canStart route g.jobAbort = true := by
    cases route <;> by_cases h : gate g true true true = "prepared" <;> simp [schedulerAllows,dispatch,canStart,h,piSerial,piParallel,piDirect]
  cases sel : selection ts c with
  | none => simp [enter,sel]
  | some t =>
    rcases e with ⟨tool,id,args⟩
    by_cases same : t = tool
    · subst tool
      cases raw : code.prepare t c.raw with
      | none => simp [enter,sel,raw]
      | some pre =>
        cases val : code.validate t pre with
        | none => simp [enter,sel,raw,val]
        | some data =>
          simp [enter,sel,raw,val,pass,stage_iff]
          grind
    · cases raw : code.prepare t c.raw <;> simp [enter,sel,raw,same]
      cases code.validate t _ <;> simp [same]

theorem model_enter_authority (cfg : Config) (all : List Tool) (old requested : List String)
    (route : PiRoute) (c : Call) (g : Gates) (code : Codec) (ctx : Bool) (e : Entry)
    (h : enter route (loadout cfg (registry cfg all) old requested) c g code ctx = some e) :
    c.name ∈ requested ∧ canActivate cfg (registry cfg all) c.name = true ∧
    registry cfg all c.name = some e.tool := by
  obtain ⟨sel, _⟩ := (enter_iff ..).mp h
  have target : e.tool.name = c.name := by simpa [selection] using List.find?_some sel
  obtain ⟨k, req, active, hit⟩ := (model_tool_iff ..).mp (List.mem_of_find?_eq_some sel)
  have eq : k = c.name := (reg_name hit).symm.trans target
  simpa only [eq] using And.intro req (And.intro active hit)

theorem nested_enter_authority (cfg : Config) (all : List Tool) (active : List String)
    (c : Call) (g : Gates) (code : Codec) (ctx : Bool) (e : Entry)
    (h : enter .direct (nested cfg active (values cfg all)) c g code ctx = some e) :
    piCallable (cfg.exposure c.name) (active.contains c.name) = true ∧
    registry cfg all c.name = some e.tool := by
  have sel := ((enter_iff ..).mp h).1
  unfold selection at sel
  rw [nested_lookup, values_find] at sel
  split at sel <;> simp_all

theorem stock_initial_names : (PiToolDefaults.requested.filter PiToolDefaults.builtins.contains) =
    ["read","bash","edit","write"] := by decide

theorem stock_model_entry (cfg : Config) (all : List Tool) (route : PiRoute)
    (c : Call) (g : Gates) (code : Codec) (ctx : Bool) (e : Entry)
    (hit : enter route (loadout cfg (registry cfg all) [] PiToolDefaults.requested) c g code ctx = some e) :
    c.name ∈ ["read","bash","edit","write"] :=
  (model_enter_authority cfg all [] PiToolDefaults.requested route c g code ctx e hit).1

end HarnessSecurity.PiInvocation
