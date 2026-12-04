import GeneratedByteAccess

namespace HarnessSecurity.ByteAccess
open Lean GatewayApply BytePreview GeneratedByteAccess

def request (peer : HttpRouting.Peer) (sid path : String) (opts : Json) : Request :=
  ⟨peer,action,Json.mkObj [("workspaceFileScopeId",.str sid),("path",.str path),("options",opts)]⟩

def values (sid path : String) (opts : Json) : HttpRouting.Entries :=
  [("workspaceFileScopeId",some (.str sid)),("path",some (.str path)),("options",some opts)]

private def optionsParam : HttpRouting.Param := ⟨"options","json","strict",false,decodeOptions⟩

theorem validates (symbol : String → Nat) (peer : HttpRouting.Peer) (sid path : String) (raw : Json) :
    HttpRouting.validate (definition symbol).schema (request peer sid path raw).raw =
      (options raw).map (values sid path) := by
  unfold HttpRouting.validate
  change (do let rows ← [WatchScope.scopeParam,WatchScope.pathParam,optionsParam].mapM _
             pure rows.flatten : Option HttpRouting.Entries) = _
  suffices step : ∀ read : HttpRouting.Param → Option HttpRouting.Entries,
      read WatchScope.scopeParam = some [("workspaceFileScopeId",some (.str sid))] →
      read WatchScope.pathParam = some [("path",some (.str path))] →
      read optionsParam = (do let value ← decodeOptions raw; return [("options",value)]) →
      (do let rows ← [WatchScope.scopeParam,WatchScope.pathParam,optionsParam].mapM read
          pure rows.flatten : Option HttpRouting.Entries) = (options raw).map (values sid path) by
    apply step <;> rfl
  intro read first second third
  simp only [List.mapM_cons,List.mapM_nil,first,second,third,decodeOptions]
  cases options raw <;> rfl

def planResources (defaults : List (String × Resolution.DefaultSource)) : Resolution.Plan :=
  ⟨defaults,none,[⟨"workspaceFileScopeId",some "session"⟩,⟨"path",none⟩,⟨"options",none⟩],[]⟩

def access (x : HttpRouting.Access) (defaults : List (String × Resolution.DefaultSource)) : HttpRouting.Access :=
  {x with resources := fun _ v =>
    Resolution.selectedSources (planResources defaults) (fun k => (HttpRouting.valueAt v k).join)}

theorem session_group (defaults : List (String × Resolution.DefaultSource)) (sid path : String) (opts : Json) :
    (Resolution.selectedSources (planResources defaults)
      (fun k => (HttpRouting.valueAt (values sid path opts) k).join)).lookup "session" = some (some [some sid]) := by
  rw [Resolution.source_precedence]
  rfl

/-- Each invocation carries its own signal and provider observations. Ref and
    deref denote the host's runtime scope object identities. -/
structure Engine where
  registry : DescriptorRegistry.State Definition
  source : String → Option Definition
  tables : HttpRouting.Tables
  policy : HttpRouting.Access
  defaults : List (String × Resolution.DefaultSource)
  host : Host
  scope : Nat → Option WatchScope.Scope
  fs : Nat → Fs
  paths : Paths
  cap : Nat
  wholeCap : Nat

def serve (e : Engine) (p : Prepared) : Option Wire := do
  match p.args with
  | [.resolved ref,.json (.str path),.json opts,.signal signal] =>
    let q ← e.scope ref
    let fs := e.fs signal
    let r ← ByteOptions.range opts
    let selected ← plan e.cap r
    let name ← selectedPath e.paths fs q.root path (ByteOptions.baseFile opts)
    let (key,stat) ← locate fs q.root name
    let bs ← readLocal fs e.wholeCap key selected
    return pack (report key stat selected bs)
  | _ => none

def reply (e : Engine) (req : Request) : Option Wire := do
  let p ← invocation e.registry e.source e.tables (access e.policy e.defaults) req e.host false
  serve e p

def granted (e : Engine) (symbol : String → Nat) (peer : HttpRouting.Peer) (sid path : String) (opts : Json) :=
  e.tables.role peer = "owner" ∨ ∃ i, Remote.permittedAt (e.policy.bindings peer
    (checked (definition symbol) (access e.policy e.defaults) (values sid path opts))) action i (Remote.session sid)

theorem admitted (e : Engine) (symbol : String → Nat) (peer : HttpRouting.Peer) (sid path : String)
    (raw : Json) (sel : Selection) (mounted : DescriptorRegistry.resolve e.registry e.source action = some (definition symbol))
    (entry : admit e.registry e.source e.tables (access e.policy e.defaults) (request peer sid path raw) = some sel) :
    e.policy.liveAtPrepare peer = true ∧ ∃ opts, options raw = some opts ∧
      sel = ⟨request peer sid path raw,definition symbol,values sid path opts⟩ ∧ granted e symbol peer sid path opts := by
  obtain ⟨live,d,v,hd,hv,gate,rfl⟩ := (admit_iff ..).1 entry
  change DescriptorRegistry.resolve e.registry e.source action = some d at hd
  rw [mounted] at hd
  cases hd
  rw [validates] at hv
  cases parsed : options raw with
  | none => simp [parsed] at hv
  | some opts =>
    rw [parsed] at hv
    cases hv
    refine ⟨live,opts,rfl,rfl,?_⟩
    by_cases owner : e.tables.role peer = "owner"
    · exact Or.inl owner
    · right
      obtain ⟨pre,post,groups⟩ := WatchScope.session_group_parts _ _ (session_group e.defaults sid path opts)
      let c := checked (definition symbol) (access e.policy e.defaults) (values sid path opts)
      change Remote.gate (e.tables.role peer == "owner") action c.groups (e.policy.available peer c)
        (e.policy.bindings peer c) = true at gate
      have gr : c.groups = Presets.resources sid pre post := groups
      have role : (e.tables.role peer == "owner") = false := by simpa using owner
      rw [role,gr] at gate
      exact (Presets.ordinary_gate_covers_session action (by decide) _ _ _ _ _ gate).2

theorem denied_before_lookup (e : Engine) (symbol : String → Nat) (peer : HttpRouting.Peer) (sid path : String)
    (raw : Json) (mounted : DescriptorRegistry.resolve e.registry e.source action = some (definition symbol))
    (denied : ∀ opts, options raw = some opts → ¬ granted e symbol peer sid path opts) :
    admit e.registry e.source e.tables (access e.policy e.defaults) (request peer sid path raw) = none := by
  cases entry : admit e.registry e.source e.tables (access e.policy e.defaults) (request peer sid path raw) with
  | none => rfl
  | some sel =>
    obtain ⟨_,opts,parsed,_,grant⟩ := admitted e symbol peer sid path raw sel mounted entry
    exact False.elim (denied opts parsed grant)

private def argList (id : Nat) (path : String) (opts : Json) : List Arg :=
  [.resolved id,.json (.str path),.json opts]

private theorem prepared_args (h : Host) (s : WatchScope.Store) (ref : WatchScope.Scope → Nat)
    (symbol : String → Nat) (req : Request) (sid path : String) (opts : Json) (p : Prepared)
    (provider : h.providers "workspaceFileScope" =
      some (WatchScope.wireProvider s ref (symbol "@deepseek-ai/dsh-session/types#SessionId")))
    (prepared : prepare h ⟨req,definition symbol,values sid path opts⟩ = some p) :
    ∃ q, WatchScope.scopeOf s sid = some q ∧
      p.args = argList (ref q) path opts ++ [.signal p.signal] := by
  let sel : Selection := ⟨req,definition symbol,values sid path opts⟩
  let opt : HttpRouting.Param := ⟨"options","json","strict",false,decodeOptions⟩
  have first : parameter h sel WatchScope.scopeParam =
      (WatchScope.scopeOf s sid).map (fun q => Arg.resolved (ref q)) := by
    have sidVal : HttpRouting.valueAt sel.values WatchScope.scopeParam.wire = some (some (.str sid)) := rfl
    simp only [parameter,sidVal]
    simp [sel,definition,WatchScope.scopeParam,GeneratedByteAccess.lookup,resolveLookup,provider,WatchScope.wireProvider,
      Pure.gaBadProvider,WatchScope.decodeText,Json.getStr?]
    change (((WatchScope.scopeOf s sid).bind fun q => some (ref q)).bind fun n => some (Arg.resolved n)) = _
    cases WatchScope.scopeOf s sid <;> rfl
  have second : parameter h sel WatchScope.pathParam = some (.json (.str path)) := rfl
  have third : parameter h sel opt = some (.json opts) := rfl
  obtain ⟨_,_,_,_,_,args,v,m,slots,_,_,rfl⟩ := (prepare_iff ..).1 prepared
  change [WatchScope.scopeParam,WatchScope.pathParam,opt].mapM (parameter h sel) = some args at slots
  simp only [List.mapM_cons,List.mapM_nil,first,second,third] at slots
  cases found : WatchScope.scopeOf s sid with
  | none => simp [found] at slots
  | some q =>
    simp [found] at slots
    subst args
    exact ⟨q,rfl,rfl⟩

/-- Successful HTTP attachment, from authorization to the actual positional
    arguments consumed by the body. The receiver and provider are stock and
    dereferencing an installed scope returns that same object. -/
theorem attachment_origin (e : Engine) (s : WatchScope.Store) (ref : WatchScope.Scope → Nat)
    (symbol : String → Nat) (peer : HttpRouting.Peer) (sid path : String) (raw : Json) (out : Wire)
    (mounted : DescriptorRegistry.resolve e.registry e.source action = some (definition symbol))
    (provider : e.host.providers "workspaceFileScope" =
      some (WatchScope.wireProvider s ref (symbol "@deepseek-ai/dsh-session/types#SessionId")))
    (objects : ∀ q, e.scope (ref q) = some q)
    (sent : reply e (request peer sid path raw) = some out) :
    e.policy.liveAtPrepare peer = true ∧
    ∃ opts p q r mode name key stat bs, options raw = some opts ∧ granted e symbol peer sid path opts ∧
      invocation e.registry e.source e.tables (access e.policy e.defaults) (request peer sid path raw) e.host false = some p ∧
      WatchScope.scopeOf s sid = some q ∧ q.sid = sid ∧
      p.args = [.resolved (ref q),.json (.str path),.json opts,.signal p.signal] ∧
      ByteOptions.range opts = some r ∧ plan e.cap r = some mode ∧
      selectedPath e.paths (e.fs p.signal) q.root path (ByteOptions.baseFile opts) = some name ∧
      locate (e.fs p.signal) q.root name = some (key,stat) ∧ readLocal (e.fs p.signal) e.wholeCap key mode = some bs ∧
      out = pack (report key stat mode bs) := by
  obtain ⟨p,entered,body⟩ := (by simpa [reply,Option.bind_eq_some_iff] using sent :
    ∃ p, invocation e.registry e.source e.tables (access e.policy e.defaults) (request peer sid path raw) e.host false = some p ∧ serve e p = some out)
  obtain ⟨sel,entry,prepared,_⟩ := (invocation_iff ..).1 entered
  obtain ⟨live,opts,decoded,rfl,grant⟩ := admitted _ _ _ _ _ _ _ mounted entry
  obtain ⟨q,hq,args⟩ := prepared_args _ _ ref _ _ _ _ _ _ provider prepared
  simp only [serve,args,argList,List.cons_append,List.nil_append,objects] at body
  simp [Option.bind_eq_some_iff] at body
  obtain ⟨r,hr,mode,hm,name,hn,key,stat,hl,bs,hb,result⟩ := body
  exact ⟨live,opts,p,q,r,mode,name,key,stat,bs,decoded,grant,entered,hq,((WatchScope.scope_iff ..).1 hq).1,
    args,hr,hm,hn,hl,hb,result.symm⟩

theorem authorized_attachment_cap (e : Engine) (s : WatchScope.Store) (ref : WatchScope.Scope → Nat)
    (symbol : String → Nat) (peer : HttpRouting.Peer) (sid path : String) (raw : Json) (out : Wire)
    (mounted : DescriptorRegistry.resolve e.registry e.source action = some (definition symbol))
    (provider : e.host.providers "workspaceFileScope" =
      some (WatchScope.wireProvider s ref (symbol "@deepseek-ai/dsh-session/types#SessionId")))
    (objects : ∀ q, e.scope (ref q) = some q)
    (bounded : ∀ signal key off len cs, 0 < len → (e.fs signal).stream key off (off + len - 1) = some cs → cs.flatten.length ≤ len)
    (sent : reply e (request peer sid path raw) = some out) :
    ∃ opts r, options raw = some opts ∧ granted e symbol peer sid path opts ∧ ByteOptions.range opts = some r ∧
      out.payload.length ≤ (if r.isSome then e.cap else e.wholeCap) := by
  obtain ⟨_,opts,p,q,r,mode,name,key,st,bs,hopt,hgrant,_,hq,hs,_,hr,hm,hn,hl,hb,rfl⟩ :=
    attachment_origin e s ref symbol peer sid path raw out mounted provider objects sent
  have ok := (preview_iff s (e.fs p.signal) e.paths e.cap e.wholeCap sid path (ByteOptions.baseFile opts) r
    (report key st mode bs)).2 ⟨q,mode,name,key,st,bs,hq,hs,hm,hn,hl,hb,rfl⟩
  exact ⟨opts,r,hopt,hgrant,hr,attachment_cap _ _ _ _ _ _ _ _ _ _ ok (bounded p.signal)⟩

end HarnessSecurity.ByteAccess
