import PiShare
import PiRotation
import «PiPrintProgram.types»

namespace HarnessSecurity.PiPrint

inductive Kind where | api | bearer deriving DecidableEq, Repr
def Kind.tag : Kind → String | .api => "api_key" | .bearer => "bearer_token"

def command (label : String) : Option Kind :=
  match Pure.ppKind label with | "api_key" => some .api | "bearer_token" => some .bearer | _ => none

theorem command_exact (s : String) (k : Kind) :
    command s = some k ↔ s = (if k = .api then "print-api-key" else "print-bearer-token") := by
  cases k <;> by_cases a : s = "print-api-key" <;> by_cases b : s = "print-bearer-token" <;>
    by_cases c : s = "check" <;> simp_all [command,Pure.ppKind]

abbrev Listing := List (String × String)
def listed (rows : Listing) (id : String) := rows.reverse.lookup id

def eligible (kind : Kind) (rows : Listing) (id : String) :=
  !Pure.ppSkip kind.tag ((listed rows id).getD "")

theorem gate (k : Kind) (rows : Listing) (id : String) :
    eligible k rows id = true ↔
    (if k = .bearer then listed rows id = some "oauth" else listed rows id ≠ some "oauth") := by
  cases k <;> cases h : listed rows id <;> simp [eligible,h,Kind.tag,Pure.ppSkip]

def minimum (k : Kind) (ms : Option Float) : Option Float :=
  if Pure.ppMinimum k.tag then some (ms.getD (Float.ofInt Pure.ppDefaultMs)) else none

structure Model where
  provider : String
  id : String
  name : String
  isAlias : Bool
  deriving Repr, DecidableEq

/-- Scalar results of JS case conversion and localeCompare. The scope is the
    pinned stock catalog with canonical nonempty provider ids. -/
structure TextOps where
  lower : String → String
  descending : String → String → Bool

structure Level where
  text : String
  /-- Nonempty suffix returned by splitProviderPrefix when this provider matches. -/
  named : Option String

def fuzzy (ops : TextOps) (q : String) (m : Model) : Bool :=
  (ops.lower m.id).contains (ops.lower q) || (ops.lower m.name).contains (ops.lower q)

def best (ops : TextOps) (pool : List Model) : Option Model :=
  let aliases := pool.filter Model.isAlias
  ((if aliases.isEmpty then pool else aliases).mergeSort (fun x y => ops.descending x.id y.id)).head?

/-- selectReference, then selectFuzzy on a single-provider pool. With only
    one provider, tie breaking by provider availability is unreachable. -/
def atLevel (ops : TextOps) (q : Level) (pool : List Model) : Option Model :=
  let exactMatch := fun t => pool.find? (fun m => ops.lower m.id == ops.lower t)
  let approx := fun t => best ops (pool.filter (fuzzy ops t))
  let raw := exactMatch q.text
  let named := q.named.bind fun t => (exactMatch t).orElse fun _ => raw.orElse fun _ => approx t
  named.orElse fun _ => raw.orElse fun _ => approx q.text

/-- Successive strict thinking-suffix removals, in their source lookup order. -/
def resolveModel (ops : TextOps) (provider : String) (models : List Model) (levels : List Level)
    (customId : Option String) : Option Model :=
  let pool := models.filter (fun m => ops.lower m.provider == ops.lower provider)
  (levels.findSome? fun q => atLevel ops q pool).orElse fun _ => do
    let id ← customId
    let anchor ← pool.head?
    -- buildFallbackModel copies a model of the anchor's provider; only its
    -- provider/id are used by the credential-selection theorems.
    return {anchor with id, name := id}

private theorem best_member (ops : TextOps) (pool : List Model) (m : Model) (h : best ops pool = some m) :
    m ∈ pool := by
  simp only [best] at h
  split at h
  · simpa using List.mem_of_mem_head? h
  · have member := List.mem_of_mem_head? h
    exact (List.mem_filter.mp (List.mem_mergeSort.mp member)).1

private theorem level_member (ops : TextOps) (q : Level) (pool : List Model) (m : Model)
    (h : atLevel ops q pool = some m) : m ∈ pool := by
  have found (t : String) (a : pool.find? (fun x => ops.lower x.id == ops.lower t) = some m) :=
    List.mem_of_find?_eq_some a
  have approx (t : String) (a : best ops (pool.filter (fuzzy ops t)) = some m) :=
    (List.mem_filter.mp (best_member _ _ _ a)).1
  unfold atLevel at h
  cases q.named <;> simp_all [Option.orElse,Option.bind] <;> grind [Option.orElse]

theorem model_provider (ops : TextOps) (provider : String) (models : List Model) (levels : List Level)
    (customId : Option String) (m : Model) (h : resolveModel ops provider models levels customId = some m) :
    ops.lower m.provider = ops.lower provider := by
  unfold resolveModel at h
  let pool := models.filter (fun x => ops.lower x.provider == ops.lower provider)
  change ((levels.findSome? (fun q => atLevel ops q pool)).orElse _) = some m at h
  cases s : levels.findSome? (fun q => atLevel ops q pool) with
  | some v =>
    simp [s] at h
    subst m
    obtain ⟨q,_,atQ⟩ := List.exists_of_findSome?_eq_some s
    exact beq_iff_eq.mp (List.mem_filter.mp (level_member ops q pool v atQ)).2
  | none =>
    cases customId <;> cases r : pool.head? <;> simp [s,pool,r] at h
    subst m
    exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_mem_head? r)).2

structure Target where
  owner : String
  model : Option (String × String) -- actual provider/id of the resolved model
  deriving Repr, DecidableEq

def Target.authProvider (t : Target) := (t.model.map Prod.fst).getD t.owner

structure Lookup where
  owner : String
  model : Option (String × String)
  deriving Repr

/-- Explicit selection can query an unlisted provider. In model-only search
    every candidate must be both listed and resolved in its provider pool. -/
def modelTargets (rows : Listing) (all : List Lookup) : List Target :=
  all.filterMap fun p => do
    guard (listed rows p.owner).isSome
    let m ← p.model
    return ⟨p.owner,some m⟩

theorem search_member (rows : Listing) (all : List Lookup) (t : Target) (h : t ∈ modelTargets rows all) :
    ∃ p ∈ all, ∃ m, p.model = some m ∧ (listed rows p.owner).isSome ∧ t = ⟨p.owner,some m⟩ := by
  obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp h
  cases l : (listed rows p.owner).isSome <;> cases m : p.model <;> simp [l,m,guard] at eq
  exact ⟨p,mem,_,m,by simp [l],eq.symm⟩

inductive Reply where | rejected | result (auth : PiShare.Auth)
structure Attempt where
  target : Target
  reply : Reply

def value (a : PiShare.Auth) := (PiShare.credential a).filter (!·.isEmpty)
def contribution (k : Kind) (rows : Listing) (a : Attempt) : Option (Target × String) := do
  guard (eligible k rows a.target.owner)
  let .result auth := a.reply | none
  let key ← value auth
  return (a.target,key)

def faults (k : Kind) (rows : Listing) (a : Attempt) :=
  eligible k rows a.target.owner && (match a.reply with | .rejected => true | _ => false)

/-- An awaited rejection aborts the loop and discards all earlier values. -/
def collect (k : Kind) (rows : Listing) : List Attempt → Option (List (Target × String))
  | [] => some []
  | a :: rest => if faults k rows a then none else
    (collect k rows rest).map (fun tail => (contribution k rows a).toList ++ tail)

theorem complete_collect (k : Kind) (rows : Listing) (history : List Attempt) :
    collect k rows history = if history.any (faults k rows) then none else some (history.filterMap (contribution k rows)) := by
  induction history with
  | nil => rfl
  | cons a rest ih =>
    cases h : faults k rows a <;> cases j : rest.any (faults k rows) <;> cases c : contribution k rows a <;>
      simp [collect,ih,h,j,c,List.filterMap]

def output (k : Kind) (rows : Listing) (history : List Attempt) : Option String := do
  let values ← collect k rows history
  guard (Pure.ppOne values.length)
  let (_,key) ← values.head?
  return Pure.ppLine key

theorem stdout_iff (k : Kind) (rows : Listing) (hist : List Attempt) (line : String) :
    output k rows hist = some line ↔ hist.any (faults k rows) = false ∧
    ∃ t key, hist.filterMap (contribution k rows) = [(t,key)] ∧ line = Pure.ppLine key := by
  rw [output,complete_collect]
  cases bad : hist.any (faults k rows)
  · simp only [Bool.false_eq_true,↓reduceIte,true_and]
    generalize hist.filterMap (contribution k rows) = hits
    cases hits with
    | nil => simp [Pure.ppOne,guard]
    | cons pair tail =>
      obtain ⟨t,key⟩ := pair
      cases tail <;> simp [Pure.ppOne,guard,eq_comm]
  · simp

theorem line_origin (k : Kind) (rows : Listing) (hist : List Attempt) (line : String)
    (printed : output k rows hist = some line) :
    ∃ a ∈ hist, ∃ auth key, eligible k rows a.target.owner = true ∧ a.reply = .result auth ∧
      PiShare.credential auth = some key ∧ key.isEmpty = false ∧ line = Pure.ppLine key := by
  obtain ⟨_,t,key,eq,rfl⟩ := (stdout_iff ..).mp printed
  have member : (t,key) ∈ hist.filterMap (contribution k rows) := by simp [eq]
  obtain ⟨a,mem,h⟩ := List.mem_filterMap.mp member
  cases ok : eligible k rows a.target.owner <;> cases reply : a.reply <;> simp [contribution,ok,reply,guard] at h
  rename_i auth
  have hk : value auth = some key := by
    cases v : value auth <;> simp [v] at h
    simp [h.2]
  have raw := Option.filter_eq_some_iff.mp hk
  exact ⟨a,mem,auth,key,ok,reply,raw.1,by simpa using raw.2,rfl⟩

inductive Selector where
  | byProvider (id : String) | byBoth (id : String) | byModel

def Selector.permits (rows : Listing) (t : Target) : Selector → Prop
  | .byModel => (listed rows t.owner).isSome = true
  | .byProvider id | .byBoth id => t.owner = id

def plan (ops : TextOps) (rows : Listing) (providers : List String) (models : List Model)
    (levels : String → List Level) (fallback : String → Option String) (request : Selector) : List Target :=
  let pick := fun id custom => (resolveModel ops id models (levels id) custom).map fun m => (m.provider,m.id)
  match request with
  | .byProvider id => if providers.contains id then [⟨id,none⟩] else []
  | .byBoth id => if providers.contains id then
      (pick id (fallback id)).toList.map (fun m => ⟨id,some m⟩) else []
  | .byModel => modelTargets rows (providers.map fun id => ⟨id,pick id none⟩)

theorem planned_provider (ops : TextOps) (rows : Listing) (providers : List String) (models : List Model)
    (levels : String → List Level) (fallback : String → Option String) (request : Selector) (t : Target)
    (found : t ∈ plan ops rows providers models levels fallback request) :
    t.owner ∈ providers ∧ ops.lower t.authProvider = ops.lower t.owner ∧
    Selector.permits rows t request := by
  cases request with
  | byProvider id =>
    obtain ⟨present,rfl⟩ := (by simpa [plan] using found : id ∈ providers ∧ t = ⟨id,none⟩)
    exact ⟨present,rfl,rfl⟩
  | byBoth id =>
    simp [plan] at found
    obtain ⟨present,m,resolved,rfl⟩ := found
    exact ⟨present, model_provider ops id models (levels id) (fallback id) m resolved,rfl⟩
  | byModel =>
    obtain ⟨p,mem,m,selected,listedId,rfl⟩ := search_member _ _ _ found
    obtain ⟨id,inRegistry,rfl⟩ := List.mem_map.mp mem
    obtain ⟨model,h,rfl⟩ := Option.map_eq_some_iff.mp selected
    exact ⟨inRegistry,model_provider ops id models (levels id) none model h,listedId⟩

/-- Final CLI reply after parsing, listing and model resolution completed.
    An observation stream may change between successive eligible lookups. -/
def execute (k : Kind) (rows : Listing) (targets : List Target) (replies : Nat → Target → Reply) :=
  output k rows (targets.mapIdx fun i t => ⟨t,replies i t⟩)

theorem requested_recipient (k : Kind) (rows : Listing) (ops : TextOps) (providers : List String)
    (models : List Model) (levels : String → List Level) (fallback : String → Option String)
    (request : Selector) (replies : Nat → Target → Reply) (line : String)
    (printed : execute k rows (plan ops rows providers models levels fallback request) replies = some line) :
    ∃ t ∈ plan ops rows providers models levels fallback request, ∃ i auth key,
      replies i t = .result auth ∧ PiShare.credential auth = some key ∧ key.isEmpty = false ∧
      line = Pure.ppLine key ∧ eligible k rows t.owner = true ∧ t.owner ∈ providers ∧
      ops.lower t.authProvider = ops.lower t.owner ∧
      Selector.permits rows t request := by
  obtain ⟨a,am,auth,key,eligibleAt,reply,material,nonempty,sink⟩ := line_origin _ _ _ _ printed
  obtain ⟨i,hi,eq⟩ := List.mem_mapIdx.mp am
  subst a
  have member := List.getElem_mem hi
  exact ⟨_,member,i,auth,key,reply,material,nonempty,sink,eligibleAt,planned_provider _ _ _ _ _ _ _ _ member⟩

structure Arguments where
  /-- trim() followed by || undefined from validateAuthCommandArgs. -/
  provider : Option String
  model : Option String
  inlineKey : Bool := false
  unknownFlags : Nat := 0
  messages : Nat := 0
  files : Nat := 0

def selector (a : Arguments) : Option Selector := do
  guard (!Pure.ppReject a.unknownFlags a.messages a.files a.inlineKey a.provider.isSome a.model.isSome)
  match a.provider,a.model with
  | some id,none => return .byProvider id
  | some id,some _ => return .byBoth id
  | none,some _ => return .byModel
  | none,none => none

/-- Only writes at the dedicated credential stdout sink. Help, failed parsing,
    runtime setup failure or a rejected list cannot reach that sink. -/
def cliSink (label : String) (a : Arguments) (mainReady : Bool) (snapshot : Option Listing)
    (ops : TextOps) (providers : List String) (models : List Model) (levels : String → List Level)
    (fallback : String → Option String) (replies : Nat → Target → Reply) : Option String := do
  guard mainReady
  let k ← command label
  let request ← selector a
  let rows ← snapshot
  execute k rows (plan ops rows providers models levels fallback request) replies

theorem cli_sink_authority (label : String) (args : Arguments) (mainReady : Bool) (snapshot : Option Listing)
    (ops : TextOps) (providers : List String) (models : List Model) (levels : String → List Level)
    (fallback : String → Option String) (replies : Nat → Target → Reply) (line : String)
    (sent : cliSink label args mainReady snapshot ops providers models levels fallback replies = some line) :
    mainReady = true ∧ ∃ k request rows, label = (if k = .api then "print-api-key" else "print-bearer-token") ∧
      selector args = some request ∧ snapshot = some rows ∧ ∃ t i auth key,
      t ∈ plan ops rows providers models levels fallback request ∧ replies i t = .result auth ∧
      PiShare.credential auth = some key ∧ key.isEmpty = false ∧ line = Pure.ppLine key ∧
      eligible k rows t.owner = true ∧ t.owner ∈ providers ∧ ops.lower t.authProvider = ops.lower t.owner ∧
      Selector.permits rows t request := by
  cases mainReady <;> simp [cliSink,guard] at sent
  cases k : command label <;> simp [k] at sent
  cases request : selector args <;> simp [request] at sent
  cases snapshot <;> simp at sent
  obtain ⟨t,mem,i,auth,key,h⟩ := requested_recipient _ _ _ _ _ _ _ _ _ _ sent
  exact ⟨rfl,_,_,_,(command_exact ..).mp k,rfl,rfl,t,i,auth,key,mem,h⟩


/-- A usable slot is counted once per candidate, even when bytes coincide. -/
theorem ambiguous_suppresses (k : Kind) (rows : Listing) (hist : List Attempt)
    (many : 1 < (hist.filterMap (contribution k rows)).length) : output k rows hist = none := by
  cases h : output k rows hist with
  | none => rfl
  | some line =>
    obtain ⟨_,t,key,eq,_⟩ := (stdout_iff ..).mp h
    simp [eq] at many

/-- Calls started before the first awaited rejection (including that call). -/
def queried (k : Kind) (rows : Listing) : List Attempt → List Target
  | [] => []
  | a::rest =>
    if eligible k rows a.target.owner then a.target :: (if faults k rows a then [] else queried k rows rest)
    else queried k rows rest

theorem query_gate (k : Kind) (rows : Listing) (hist : List Attempt) (t : Target)
    (called : t ∈ queried k rows hist) : eligible k rows t.owner = true := by
  induction hist with
  | nil => simp [queried] at called
  | cons a rest ih =>
    cases e : eligible k rows a.target.owner <;> simp [queried,e] at called
    · exact ih called
    · rcases called with rfl | tail
      · exact e
      · exact ih tail.2

def finish (k : Kind) (rows : Listing) (hist : List Attempt) : Option (List String) :=
  (collect k rows hist).map (List.map (fun v => v.1.owner))

/-- Public facts for comparing two executions. An unqueried row contributes
    neither a fault nor a value, whatever was supplied as its potential reply. -/
def shape (k : Kind) (rows : Listing) (a : Attempt) : Bool × Option String :=
  (faults k rows a,(contribution k rows a).map (fun item => item.1.owner))

theorem finish_shapes (k : Kind) (rows : Listing) (hist : List Attempt) :
    finish k rows hist =
      let shapes := hist.map (shape k rows)
      if shapes.any Prod.fst then none else some (shapes.filterMap Prod.snd) := by
  simp [finish,complete_collect,shape,List.any_map,List.filterMap_map,Function.comp_def]
  split <;> simp [List.map_filterMap]

theorem ambiguity_names_public (k : Kind) (rows : Listing) (left right : List Attempt)
    (same : left.map (shape k rows) = right.map (shape k rows)) :
    finish k rows left = finish k rows right := by rw [finish_shapes,finish_shapes,same]

/-- The explicit provider spelling is preserved when the catalog has a unique
    spelling for each case-folded provider id, as in the stock registry. -/
theorem canonical_model (ops : TextOps) (provider : String) (models : List Model) (levels : List Level)
    (customId : Option String) (m : Model) (selected : resolveModel ops provider models levels customId = some m)
    (canonical : ∀ x ∈ models, ops.lower x.provider = ops.lower provider → x.provider = provider) :
    m.provider = provider := by
  let pool := models.filter fun x => ops.lower x.provider == ops.lower provider
  have owns (x : Model) (hx : x ∈ pool) : x.provider = provider :=
    canonical x (List.mem_filter.mp hx).1 (beq_iff_eq.mp (List.mem_filter.mp hx).2)
  change ((levels.findSome? (fun q => atLevel ops q pool)).orElse _) = some m at selected
  cases h : levels.findSome? (fun q => atLevel ops q pool) with
  | some v =>
    simp [h] at selected
    obtain ⟨q,_,res⟩ := List.exists_of_findSome?_eq_some h
    exact selected ▸ owns v (level_member _ _ _ _ res)
  | none =>
    cases customId <;> cases r : pool.head? <;> simp [h,pool,r] at selected
    subst m
    have mem := List.mem_of_mem_head? r
    have owner := owns _ mem
    exact owner


/-- Stock ChatGPT OAuth, direct provider selection and no key/header override.
    Keep absent resolution distinct from rejection in the general loop. Both
    suppress stdout for this single-provider command. -/
def bearerCall (ms : Option Float) (c : PiRotation.Call) : PiRotation.Call :=
  {c with use := .auth (minimum .bearer ms)}

def tokenReply (token : Option String) : Reply :=
  match token with | none => .rejected | some v => .result ⟨v,[]⟩

def stockPrint (ms : Option Float) (c : PiRotation.Call) (locked : Option PiOAuth.Stored) (cancel : Bool) :=
  output .bearer [("openai","oauth")] [⟨⟨"openai",none⟩,tokenReply (PiRotation.access cancel (bearerCall ms c) locked)⟩]

theorem stock_print_iff (ms : Option Float) (c : PiRotation.Call) (locked : Option PiOAuth.Stored)
    (cancel : Bool) (line : String) :
    stockPrint ms c locked cancel = some line ↔
      ∃ key, PiRotation.access cancel (bearerCall ms c) locked = some key ∧
        key.isEmpty = false ∧ line = Pure.ppLine key := by
  cases h : PiRotation.access cancel (bearerCall ms c) locked with
  | none => simp [stockPrint,h,output,collect,faults,tokenReply,eligible,listed,Kind.tag,Pure.ppSkip]
  | some key =>
    by_cases e : key = "" <;>
      simp [stockPrint,h,output,collect,faults,tokenReply,eligible,listed,Kind.tag,Pure.ppSkip,contribution,
        guard,value,PiShare.credential,e,Option.filter,Pure.ppOne]
    grind

theorem stock_expiry_evidence (ms : Option Float) (c : PiRotation.Call) (locked : Option PiOAuth.Stored)
    (cancel : Bool) (line : String) (printed : stockPrint ms c locked cancel = some line) :
    let call := bearerCall ms c
    cancel = false ∧ ∃ key, line = Pure.ppLine key ∧ key.isEmpty = false ∧
      ((PiRotation.wantsLock call = false ∧ call.seen.access = key) ∨
        (PiRotation.canStart call = true ∧ call.beforeWriteOK = true ∧ call.afterWriteOK = true ∧
          ∃ s, locked = some s ∧
          ((PiRotation.needs call.use call.lockedAt s = false ∧ PiRotation.postReject call.use call.postAt s = false ∧ s.access = key) ∨
           (PiRotation.needs call.use call.lockedAt s = true ∧ call.writeOK = true ∧
              ∃ g, PiRotation.newGrant call locked = some g ∧
                PiRotation.postReject call.use call.postAt (PiRotation.memory g) = false ∧ g.access = key)))) := by
  obtain ⟨key,token,nonempty,sink⟩ := (stock_print_iff ..).mp printed
  obtain ⟨live,origin⟩ := (PiRotation.delivered_source ..).mp token
  exact ⟨live,key,sink,nonempty,origin⟩

/-- Stock DeepSeek, explicit provider and the source's plain environment-key
    handler. The listing and later slot read are separate observations. Here
    there are no per-command key overrides or extra authorization headers. -/
def deepseekPrint (rows : Listing) (store : String → PiDeepSeek.Record) (env : String → Option String) :=
  let granted := PiDeepSeek.resolve store env
  output .api rows [⟨⟨"deepseek",none⟩,tokenReply (granted.map PiDeepSeek.Grant.key)⟩]

theorem deepseek_print_iff (rows : Listing) (store : String → PiDeepSeek.Record)
    (env : String → Option String) (line : String) :
    deepseekPrint rows store env = some line ↔
      listed rows "deepseek" ≠ some "oauth" ∧
      ∃ g, PiDeepSeek.resolve store env = some g ∧ line = Pure.ppLine g.key := by
  cases allowed : eligible .api rows "deepseek" with
  | false =>
    have denied : listed rows "deepseek" = some "oauth" := by
      by_contra h
      have yes := (gate .api rows "deepseek").mpr h
      simp [allowed] at yes
    simp [deepseekPrint,output,collect,faults,contribution,allowed,guard,Pure.ppOne,denied]
  | true =>
    have permit : listed rows "deepseek" ≠ some "oauth" := (gate ..).mp allowed
    cases grant : PiDeepSeek.resolve store env with
    | none => simp [deepseekPrint,output,collect,faults,allowed,grant,tokenReply]
    | some g =>
      have nonempty : g.key.isEmpty = false := by
        rcases PiDeepSeek.selected_material _ _ _ grant with ⟨_,h,_⟩ | ⟨_,_,h,_⟩ <;> exact h
      simp [deepseekPrint,output,collect,faults,contribution,allowed,grant,tokenReply,guard,
        value,PiShare.credential,nonempty,Option.filter,Pure.ppOne,permit]
      exact eq_comm

theorem deepseek_print_source (rows : Listing) (store : String → PiDeepSeek.Record)
    (env : String → Option String) (line : String) (printed : deepseekPrint rows store env = some line) :
    listed rows "deepseek" ≠ some "oauth" ∧ ∃ key, line = Pure.ppLine key ∧ key.isEmpty = false ∧
      (store "deepseek" = .key key ∨
       ((store "deepseek" = .absent ∨ store "deepseek" = .key "") ∧ env "DEEPSEEK_API_KEY" = some key)) := by
  obtain ⟨pass,g,grant,lineEq⟩ := (deepseek_print_iff ..).mp printed
  rcases PiDeepSeek.selected_material _ _ _ grant with ⟨record,nonempty,_⟩ | ⟨record,ambient,nonempty,_⟩
  · exact ⟨pass,g.key,lineEq,nonempty,Or.inl record⟩
  · exact ⟨pass,g.key,lineEq,nonempty,Or.inr ⟨record,ambient⟩⟩

end HarnessSecurity.PiPrint
