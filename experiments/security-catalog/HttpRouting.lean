import HostAdmission
import Remote
import HttpNames
import «HttpRoutingProgram.types»
import Lean.Data.Json

namespace HarnessSecurity.HttpRouting
open Lean Pure
abbrev Peer := HostAdmission.Peer

def budget (limit received : Nat) : List Nat → Bool
  | [] => true
  | size :: rest => !httpOverBudget (received + size : Nat) limit && budget limit (received + size) rest

theorem buffered_budget_exact (limit received : Nat) (sizes : List Nat) (initial : received ≤ limit) :
    budget limit received sizes = true ↔ received + sizes.sum ≤ limit := by
  induction sizes generalizing received with
  | nil => simp [budget,initial]
  | cons x xs ih =>
    by_cases ok : received + x ≤ limit
    · have stepOK : httpOverBudget ((received : Int) + (x : Int)) limit = false := by simp [httpOverBudget]; omega
      simp [budget,stepOK,ih _ ok,Nat.add_assoc]
    · have total : ¬ received + (x + xs.sum) ≤ limit := by omega
      have stepBad : httpOverBudget ((received : Int) + (x : Int)) limit = true := by simp [httpOverBudget]; omega
      simp [budget,stepBad,total]

structure Carrier where
  responseGone : Bool := false
  continued : Bool := true
  buffered : Bool := true
  declaredTooLarge : Bool := false
  chunks : List Nat := []
  limit : Nat := 314572800
  constructed : Bool := true

def carrierOK (c : Carrier) :=
  !httpMountStops false c.responseGone && c.continued &&
  (!c.buffered || (!c.declaredTooLarge && budget c.limit 0 c.chunks)) && c.constructed

private def segmentChar (c : Char) :=
  c.isAlphanum || c == '_' || c == '$' || c == '.' || c == '-'

def endpoint (path : String) : Option String := do
  let pathPrefix := HttpNames.apiPrefix ++ "/"
  if !path.startsWith pathPrefix then none else
    let e := (path.drop pathPrefix.length).toString
    if (e.splitOn "/").all (fun s => !s.isEmpty && s != "." && s != ".." && s.toList.all segmentChar)
    then some e else none

def ordinaryName (ep : String) := match ep.splitOn "/" with
  | [ns,m] => !ns.isEmpty && !m.isEmpty
  | _ => false

structure Envelope where
  wireName : String
  payload : Json

def decode (j : Json) : Option Envelope := do
  let kind ← (j.getObjVal? "type").toOption
  if kind != toJson "client-request" then none else
    let id ← (j.getObjVal? "rpcId").toOption
    let _ ← id.getStr?.toOption
    let m ← (j.getObjVal? "method").toOption
    let name ← m.getStr?.toOption
    let payload ← (j.getObjVal? "payload").toOption
    some ⟨name,payload⟩

def arguments (payload : Json) : Option Json := do
  let obj ← payload.getObj?.toOption
  let args ← (payload.getObjVal? "args").toOption
  if httpBadPayload true true (obj.size == 1) true args.getObj?.isOk args.getObj?.isOk then none else some args

structure Request where
  path : String
  verb : String
  media : String -- header value after the source split, trim and lowercase
  body : Option Json -- parsed JSON, with none for a read or syntax error

structure Tables where
  exact : String → String → Option Nat
  interceptor : Bool
  active : String → Bool
  seen : String → Bool
  sourceClaim : String → Bool
  role : Peer → String
  live : Peer → Bool

def claims (t : Tables) (ep : String) :=
  ep == HttpNames.eventResult || (ordinaryName ep && (t.active ep || t.seen ep || t.sourceClaim ep))

inductive Target
  | exact (route : Nat)
  | reply (p : Peer) (payload : Json)
  | ordinary (p : Peer) (ep : String) (args : Json)


/-- The ordinary observation is entry to prepareInvocation with the object
returned by remoteRequest. reply observes the separate event-result handler. -/
def wireTarget (t : Tables) (r : Request) (p : Peer) (ep : String) (env : Envelope) : Option Target :=
  if httpNoInterceptor false (!t.interceptor) (claims t ep) || httpWrongMethod r.verb false ||
    httpWrongMedia r.media || httpMethodMismatch env.wireName ep then none
  else if ep = HttpNames.eventResult then some (.reply p env.payload)
  else if !t.live p || !ordinaryName ep then none
  else (arguments env.payload).map (.ordinary p ep)

def route (t : Tables) (r : Request) (p : Peer) : Option Target :=
  match t.exact r.path r.verb with
  | some id => if httpNotOwner (t.role p) then none else some (.exact id)
  | none => match endpoint r.path, r.body.bind decode with
    | some ep, some env => wireTarget t r p ep env
    | _, _ => none

/-- The selector is generated from the ordered statements of both TypeScript
fetch handlers. Defaults fill unused arguments of the total Lean function. -/
def routeFromAst (t : Tables) (r : Request) (p : Peer) : Option Target :=
  let exactRoute := t.exact r.path r.verb
  let name := endpoint r.path
  let message := r.body.bind decode
  let ep := name.getD ""
  let env := message.getD ⟨"",.null⟩
  let tag := httpRouteStage exactRoute.isSome (t.role p) name.isNone (!t.interceptor)
    (claims t ep) r.verb r.media r.body.isSome message.isSome env.wireName ep
  if tag = "exact" then exactRoute.map Target.exact else
    if tag ≠ "rpc" then none else
      if ep = HttpNames.eventResult then some (.reply p env.payload) else
        if !t.live p || !ordinaryName ep then none else (arguments env.payload).map (.ordinary p ep)

theorem extracted_selection_eq (t : Tables) (r : Request) (p : Peer) :
    routeFromAst t r p = route t r p := by
  cases hx : t.exact r.path r.verb with
  | some id =>
    cases ho : httpNotOwner (t.role p) <;> simp [routeFromAst,route,httpRouteStage,hx,ho]
  | none =>
    cases hn : endpoint r.path with
    | none => simp [routeFromAst,route,hx,hn,httpRouteStage,httpNoInterceptor]
    | some ep =>
      cases hb : r.body with
      | none =>
        simp [routeFromAst,route,hx,hn,hb,httpRouteStage]
      | some body =>
        cases hm : decode body with
        | none =>
          simp [routeFromAst,route,hx,hn,hb,hm,httpRouteStage]
        | some env =>
          simp [routeFromAst,route,wireTarget,hx,hn,hb,hm,httpRouteStage]
          split_ifs <;> simp_all

def dispatch (web : Option (Option Peer)) (c : Carrier) (t : Tables) (r : Request) : Option Target := do
  let some p ← web | none
  if carrierOK c then routeFromAst t r p else none

def ordinaryInputs (t : Tables) (r : Request) (ep : String) (args : Json) : Prop :=
  t.exact r.path r.verb = none ∧ endpoint r.path = some ep ∧ t.interceptor = true ∧
    claims t ep = true ∧ r.verb = "POST" ∧ r.media = "application/json" ∧ ep ≠ HttpNames.eventResult ∧
    ordinaryName ep = true ∧ ∃ body env, r.body = some body ∧ decode body = some env ∧
      env.wireName = ep ∧ arguments env.payload = some args

private theorem wire_ne_exact (t : Tables) (r : Request) (p : Peer) (ep : String) (env : Envelope) (id : Nat) :
    wireTarget t r p ep env ≠ some (.exact id) := by
  unfold wireTarget
  split_ifs <;> simp

private theorem wire_ordinary (t : Tables) (r : Request) (p q : Peer) (k ep : String) (env : Envelope) (a : Json) :
    wireTarget t r p k env = some (.ordinary q ep a) ↔
    q = p ∧ t.live p = true ∧ k = ep ∧ t.interceptor = true ∧ claims t k = true ∧ r.verb = "POST" ∧
    r.media = "application/json" ∧ k ≠ HttpNames.eventResult ∧ ordinaryName k = true ∧
    env.wireName = k ∧ arguments env.payload = some a := by
  unfold wireTarget
  split_ifs <;> simp_all [httpNoInterceptor,httpWrongMethod,httpWrongMedia,httpMethodMismatch] <;> grind

theorem exact_route_iff (t : Tables) (r : Request) (p : Peer) (id : Nat) :
    route t r p = some (.exact id) ↔ t.exact r.path r.verb = some id ∧ t.role p = "owner" := by
  cases x : t.exact r.path r.verb with
  | some n => simp [route,x,httpNotOwner]; grind
  | none =>
    cases hn : endpoint r.path <;> cases hb : r.body.bind decode <;> simp [route,x,hn,hb,wire_ne_exact]

theorem ordinary_route_iff (t : Tables) (r : Request) (p q : Peer) (ep : String) (args : Json) :
    route t r p = some (.ordinary q ep args) ↔ q = p ∧ t.live p = true ∧ ordinaryInputs t r ep args := by
  cases x : t.exact r.path r.verb with
  | some id => simp [route,x,ordinaryInputs]
  | none =>
    cases hn : endpoint r.path with
    | none => simp [route,x,hn,ordinaryInputs]
    | some actual =>
      cases hb : r.body.bind decode with
      | none =>
        simp [route,x,hn,hb,ordinaryInputs]
        grind [Option.bind_eq_some_iff]
      | some env =>
        simp only [route,x,hn,hb,wire_ordinary,ordinaryInputs,Option.some.injEq,true_and]
        grind [Option.bind_eq_some_iff]

theorem dispatch_ordinary (web : Option (Option Peer)) (c : Carrier) (t : Tables) (r : Request)
    (p : Peer) (ep : String) (a : Json) :
    dispatch web c t r = some (.ordinary p ep a) ↔
    web = some (some p) ∧ carrierOK c = true ∧ t.live p = true ∧ ordinaryInputs t r ep a := by
  cases web with
  | none => simp [dispatch]
  | some admitted =>
    cases admitted with
    | none => simp [dispatch]
    | some q =>
      cases h : carrierOK c <;> simp [dispatch,h,extracted_selection_eq,ordinary_route_iff]
      grind

theorem dispatch_exact (web : Option (Option Peer)) (c : Carrier) (t : Tables) (r : Request) (id : Nat) :
    dispatch web c t r = some (.exact id) ↔
    ∃ p, web = some (some p) ∧ carrierOK c = true ∧ t.exact r.path r.verb = some id ∧ t.role p = "owner" := by
  cases web with
  | none => simp [dispatch]
  | some admitted =>
    cases admitted with
    | none => simp [dispatch]
    | some q => cases h : carrierOK c <;> simp [dispatch,h,extracted_selection_eq,exact_route_iff]

theorem default_exact_credential (existsRoute aborted destroyed trusted before after : Bool)
    (initial post : HostAdmission.Lifetime) (b a : HostAdmission.CookieRead) (browser : Peer)
    (ops : String → Option Peer) (peerDead hostDead : Peer → Bool) (c : Carrier) (t : Tables) (r : Request) (id : Nat) :
    let fs := [HostAdmission.tokenFrame (HostAdmission.cookiesSelect b a browser ops) before after post peerDead]
    let web := HostAdmission.delivery existsRoute aborted destroyed (HostAdmission.authorize "required" trusted initial fs hostDead)
    dispatch web c t r = some (.exact id) ↔
    ∃ p, (existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ trusted = true ∧
      HostAdmission.stopped initial = false ∧ before = true ∧ HostAdmission.stopped post = false ∧ after = true ∧
      peerDead p = false ∧ hostDead p = false ∧
      (((∃ cred, HostAdmission.valid b cred ∧ cred.credential = .browser) ∧ p = browser) ∨
        ((¬ ∃ cred, HostAdmission.valid b cred ∧ cred.credential = .browser) ∧
          ∃ cred id, HostAdmission.valid a cred ∧ cred.credential = .api id ∧ ops id = some p))) ∧
      carrierOK c = true ∧ t.exact r.path r.verb = some id ∧ t.role p = "owner" := by
  simp only [dispatch_exact,HostAdmission.default_http_credential]

private theorem wire_reply (t : Tables) (r : Request) (p q : Peer) (ep : String) (env : Envelope) (data : Json) :
    wireTarget t r p ep env = some (.reply q data) ↔ q = p ∧ ep = HttpNames.eventResult ∧
    t.interceptor = true ∧ r.verb = "POST" ∧ r.media = "application/json" ∧ env.wireName = ep ∧ env.payload = data := by
  unfold wireTarget
  split_ifs <;> simp_all [claims,httpNoInterceptor,httpWrongMethod,httpWrongMedia,httpMethodMismatch] <;> grind

theorem reply_route_iff (t : Tables) (r : Request) (p q : Peer) (data : Json) :
    route t r p = some (.reply q data) ↔ q = p ∧ t.exact r.path r.verb = none ∧
    endpoint r.path = some HttpNames.eventResult ∧ t.interceptor = true ∧ r.verb = "POST" ∧ r.media = "application/json" ∧
    ∃ env, r.body.bind decode = some env ∧ env.wireName = HttpNames.eventResult ∧ env.payload = data := by
  cases x : t.exact r.path r.verb with
  | some id => simp [route,x]
  | none =>
    cases e : endpoint r.path <;> cases v : r.body.bind decode <;>
      simp [route,x,e,v,wire_reply]
    grind

/-- Inputs observed after the live-peer check, descriptor resolution and
argument validation in prepareInvocation. Resource groups can depend on the
validated arguments. A policy table is sampled for the actual peer and call. -/
structure Param where
  wire : String
  source : String
  mode : String
  acceptsUndefined : Bool
  -- Outer none denotes a codec error; some none denotes JS undefined.
  decode : Json → Option (Option Json)

structure Descriptor where
  action : String
  contextKey : Option String
  params : List Param

abbrev Entries := List (String × Option Json)

def expectedKeys (d : Descriptor) := d.contextKey.toList ++ d.params.map Param.wire

def mayOmit (d : Descriptor) (key : String) := d.params.any fun p =>
  p.wire == key && httpMayOmit p.source p.acceptsUndefined p.mode

def keysOK (d : Descriptor) (keys : List String) :=
  keys.all (expectedKeys d |>.contains ·) &&
    (expectedKeys d).all (fun key => keys.contains key || mayOmit d key)

private def paramEntries (raw : Json) (p : Param) : Option Entries := do
  match (raw.getObjVal? p.wire).toOption with
  | none => return []
  | some v =>
    let value ← if p.source = "json" && httpStrictCodec p.mode then p.decode v else some (some v)
    return [(p.wire,value)]

def validate (d : Descriptor) (raw : Json) : Option Entries := do
  let obj ← raw.getObj?.toOption
  if !keysOK d obj.keys then none else
    let ctx := d.contextKey.toList.map (fun k => (k,(raw.getObjVal? k).toOption))
    let fields ← d.params.mapM (paramEntries raw)
    return ctx ++ fields.flatten

/-- Object.fromEntries applies assignments in order. This lookup preserves
both an absent field and an own field whose decoded value is undefined. -/
def valueAt (rows : Entries) (key : String) :=
  (rows.reverse.find? (fun kv => kv.1 == key)).map Prod.snd

theorem keys_exact (d : Descriptor) (keys : List String) : keysOK d keys = true ↔
    (∀ key ∈ keys, key ∈ expectedKeys d) ∧
    (∀ key ∈ expectedKeys d, key ∈ keys ∨
      ∃ p ∈ d.params, p.wire = key ∧ p.source = "json" ∧ (p.acceptsUndefined = true ∨ p.mode = "src-json")) := by
  simp [keysOK,mayOmit,httpMayOmit]

private theorem one_param_fields (raw : Json) (p : Param) (rows : Entries)
    (h : paramEntries raw p = some rows) : ∀ kv ∈ rows, kv.1 = p.wire := by
  cases hv : (raw.getObjVal? p.wire).toOption with
  | none => simp [paramEntries,hv] at h; subst rows; simp
  | some v =>
    by_cases strict : p.source = "json" ∧ httpStrictCodec p.mode = true
    · cases hd : p.decode v <;> simp [paramEntries,hv,strict,hd] at h
      subst rows
      simp
    · simp [paramEntries,hv,strict] at h
      subst rows
      simp

private theorem param_field_origin (ps : List Param) (raw : Json) (pieces : List Entries)
    (done : ps.mapM (paramEntries raw) = some pieces) :
    ∀ kv ∈ pieces.flatten, ∃ p ∈ ps, ∃ rows, paramEntries raw p = some rows ∧ kv ∈ rows := by
  induction ps generalizing pieces with
  | nil =>
    change some [] = some pieces at done
    cases done
    simp
  | cons p ps ih =>
    cases hx : paramEntries raw p with
    | none => simp [List.mapM_cons,hx] at done
    | some head =>
      cases ht : ps.mapM (paramEntries raw) with
      | none => simp [List.mapM_cons,hx,ht] at done
      | some tail =>
        simp [List.mapM_cons,hx,ht] at done
        subst pieces
        intro kv member
        rcases List.mem_append.mp member with left | right
        · exact ⟨p,by simp,head,hx,left⟩
        · obtain ⟨q,hq,rows,source,mem⟩ := ih _ ht kv right
          exact ⟨q,List.mem_cons_of_mem _ hq,rows,source,mem⟩

theorem validated_fields_declared (d : Descriptor) (raw : Json) (rows : Entries)
    (ok : validate d raw = some rows) : ∀ kv ∈ rows, kv.1 ∈ expectedKeys d := by
  cases ho : raw.getObj?.toOption with
  | none => simp [validate,ho] at ok
  | some obj =>
    cases hk : keysOK d obj.keys with
    | false => simp [validate,ho,hk] at ok
    | true =>
      cases hp : d.params.mapM (paramEntries raw) with
      | none => simp [validate,ho,hp] at ok
      | some parts =>
        simp [validate,ho,hk,hp] at ok
        subst rows
        intro kv member
        rcases List.mem_append.mp member with ctx | param
        · obtain ⟨key,keyMem,eq⟩ := List.mem_map.mp ctx
          subst kv
          exact List.mem_append_left _ keyMem
        · obtain ⟨p,member,rs,projected,mem⟩ := param_field_origin _ _ _ hp kv param
          exact List.mem_append_right _ (List.mem_map.mpr ⟨p,member,(one_param_fields _ _ _ projected kv mem).symm⟩)

/-- Follow a decoded JSON field through ordered Object.fromEntries to the raw
    request. Every descriptor entry for this wire must use the indicated codec. -/
theorem strict_value_origin (d : Descriptor) (raw : Json) (values : Entries) (key : String)
    (output : Json) (codec : Json → Option Json) (direct : d.contextKey = none)
    (kind : ∀ p ∈ d.params, p.wire = key → p.source = "json" ∧ p.mode = "strict" ∧
      ∀ j, p.decode j = (codec j).map some)
    (valid : validate d raw = some values) (field : valueAt values key = some (some output)) :
    ∃ input, (raw.getObjVal? key).toOption = some input ∧ codec input = some output := by
  obtain ⟨pair,found,snd⟩ := Option.map_eq_some_iff.mp field
  have name : pair.1 = key := by simpa using List.find?_some found
  have member := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
  cases ho : raw.getObj?.toOption with
  | none => simp [validate,ho] at valid
  | some obj =>
    cases hk : keysOK d obj.keys with
    | false => simp [validate,ho,hk] at valid
    | true =>
      cases hp : d.params.mapM (paramEntries raw) with
      | none => simp [validate,ho,hp] at valid
      | some parts =>
        simp [validate,ho,hk,hp,direct] at valid
        subst values
        obtain ⟨p,hp,rows,projected,atRow⟩ := param_field_origin _ _ _ hp pair member
        have wire := (one_param_fields _ _ _ projected pair atRow).symm.trans name
        obtain ⟨json,strict,decoder⟩ := kind p hp wire
        cases hi : (raw.getObjVal? key).toOption with
        | none =>
          simp [paramEntries,wire,hi] at projected
          subst rows
          simp at atRow
        | some input =>
          cases hc : codec input <;>
            simp [paramEntries,wire,hi,json,strict,Pure.httpStrictCodec,decoder,hc] at projected
          subst rows
          simp at atRow
          exact ⟨input,rfl,by grind⟩

structure Checked where
  action : String
  validated : Entries
  groups : Remote.IdGroups

structure Access where
  liveAtPrepare : Peer → Bool
  descriptor : String → Option Descriptor
  resources : Descriptor → Entries → Remote.IdGroups
  available : Peer → Checked → Bool
  bindings : Peer → Checked → Remote.Snapshot

def Access.checkArgs (x : Access) (ep : String) (raw : Json) : Option Checked := do
  let d ← x.descriptor ep
  let values ← validate d raw
  return ⟨d.action,values,x.resources d values⟩

def passes (x : Access) (t : Tables) (p : Peer) (ep : String) (raw : Json) :=
  x.liveAtPrepare p && (x.checkArgs ep raw).any fun d =>
    Remote.gate (t.role p == "owner") d.action d.groups (x.available p d) (x.bindings p d)

def lookupReached (target : Option Target) (t : Tables) (x : Access) :=
  match target with
  | some (.ordinary p ep a) => passes x t p ep a
  | _ => false

private theorem passes_iff (x : Access) (t : Tables) (p : Peer) (ep : String) (a : Json) :
    passes x t p ep a = true ↔ x.liveAtPrepare p = true ∧
      ∃ d, x.checkArgs ep a = some d ∧
        (t.role p = "owner" ∨ ∃ rs, Remote.callResources d.groups = some rs ∧
          (d.action = "remoteAccess/follow" ∨ (x.available p d = true ∧
            ∀ i resource, rs[i]? = some resource → Remote.permittedAt (x.bindings p d) d.action i resource))) := by
  cases h : x.checkArgs ep a <;> simp [passes,h,Remote.gateway_iff]

private theorem lookup_iff (target : Option Target) (t : Tables) (x : Access) :
    lookupReached target t x = true ↔ ∃ p ep a, target = some (.ordinary p ep a) ∧ passes x t p ep a = true := by
  cases target with
  | none => simp [lookupReached]
  | some dst => cases dst <;> simp [lookupReached]

theorem required_receiver_lookup (existsRoute aborted destroyed trusted : Bool) (initial : HostAdmission.Lifetime)
    (fs : List HostAdmission.Frame) (hostDead : Peer → Bool) (c : Carrier) (t : Tables) (r : Request) (x : Access) :
    let web := HostAdmission.delivery existsRoute aborted destroyed (HostAdmission.authorize "required" trusted initial fs hostDead)
    lookupReached (dispatch web c t r) t x = true ↔
    ∃ p ep a, (existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ trusted = true ∧
      HostAdmission.stopped initial = false ∧ hostDead p = false ∧
      ∃ prior f later, fs = prior ++ f :: later ∧ (∀ g ∈ prior, HostAdmission.decision g = none) ∧
        HostAdmission.verified f p) ∧
      carrierOK c = true ∧ t.live p = true ∧ ordinaryInputs t r ep a ∧ x.liveAtPrepare p = true ∧
      ∃ d, x.checkArgs ep a = some d ∧
        (t.role p = "owner" ∨ ∃ rs, Remote.callResources d.groups = some rs ∧
          (d.action = "remoteAccess/follow" ∨ (x.available p d = true ∧
            ∀ i resource, rs[i]? = some resource → Remote.permittedAt (x.bindings p d) d.action i resource))) := by
  simp only [lookup_iff,dispatch_ordinary,HostAdmission.responder_identity,passes_iff,and_assoc]

end HarnessSecurity.HttpRouting
