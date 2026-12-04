import GeneratedWatch

namespace HarnessSecurity.WatchInvocation
open WatchScope GeneratedWatch

def wireArgs (sid path : String) : Lean.Json :=
  Lean.Json.mkObj [("workspaceFileScopeId",.str sid),("path",.str path)]

def values (sid path : String) : HttpRouting.Entries :=
  [("workspaceFileScopeId",some (.str sid)),("path",some (.str path))]

theorem validates_request (symbol : String → Nat) (sid path : String) :
    HttpRouting.validate (definition symbol).schema (wireArgs sid path) = some (values sid path) := by
  rfl

/-- Resource computation for this method, with arbitrary registered defaults.
    Its stock decorator declares no method-specific readers. -/
def access (x : HttpRouting.Access) (defaults : List (String × Resolution.DefaultSource)) :
    HttpRouting.Access :=
  {x with resources := fun _ v =>
    Resolution.selectedSources (resourcePlan defaults []) (fun k => (HttpRouting.valueAt v k).join)}

def request (peer : HttpRouting.Peer) (sid path : String) : GatewayApply.Request :=
  ⟨peer,action,wireArgs sid path⟩

/-- Denial stops at admission, before any session lookup or watcher setup. -/
theorem denied_before_lookup (symbol : String → Nat) (reg : DescriptorRegistry.State GatewayApply.Definition)
    (src : String → Option GatewayApply.Definition) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (defaults : List (String × Resolution.DefaultSource)) (peer : HttpRouting.Peer) (sid path : String)
    (mounted : DescriptorRegistry.resolve reg src action = some (definition symbol))
    (member : t.role peer ≠ "owner")
    (denied : ¬ ∃ i, Remote.permittedAt
      (x.bindings peer (GatewayApply.checked (definition symbol) (access x defaults) (values sid path)))
      action i (Remote.session sid)) :
    GatewayApply.admit reg src t (access x defaults) (request peer sid path) = none := by
  cases reached : GatewayApply.admit reg src t (access x defaults) (request peer sid path) with
  | none => rfl
  | some sel =>
    obtain ⟨_,d,v,hd,hv,gate,_⟩ := (GatewayApply.admit_iff ..).1 reached
    change DescriptorRegistry.resolve reg src action = some d at hd
    rw [mounted] at hd
    cases hd
    change HttpRouting.validate (definition symbol).schema (wireArgs sid path) = some v at hv
    rw [validates_request] at hv
    cases hv
    let checked := GatewayApply.checked (definition symbol) (access x defaults) (values sid path)
    have group : checked.groups.lookup "session" = some (some [some sid]) :=
      session_resource defaults [] _ sid rfl rfl
    obtain ⟨before,after,located⟩ := session_group_parts _ _ group
    change Remote.gate (t.role peer == "owner") action checked.groups (x.available peer checked)
      (x.bindings peer checked) = true at gate
    have role : (t.role peer == "owner") = false := by simpa using member
    rw [role,located] at gate
    exact False.elim (denied (Presets.ordinary_gate_covers_session action (by decide) _ _ _ _ _ gate).2)

/-- A mounted reference is a deployment assumption. The method name,
    parameter codecs and order, wire type, stream bit and cancellation slot
    are computed from the Typert host artifact. -/
theorem registered_subscription
    (symbol : String → Nat) (reg : DescriptorRegistry.State GatewayApply.Definition)
    (src : String → Option GatewayApply.Definition) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (defaults : List (String × Resolution.DefaultSource)) (s : Store) (b : Backend) (stops : Stops)
    (h : GatewayApply.Host) (ref : Scope → Nat) (peer : HttpRouting.Peer) (sid path : String)
    (e : DescriptorRegistry.Entry GatewayApply.Definition) (p : GatewayApply.Prepared) (out : Ready)
    (mounted : reg.entries action = some e) (stock : e.descriptor.value = definition symbol)
    (provider : h.providers "workspaceFileScope" =
      some (wireProvider s ref (symbol "@deepseek-ai/dsh-session/types#SessionId")))
    (entered : GatewayApply.invocation reg src t (access x defaults) (request peer sid path) h true = some p)
    (ready : start s b stops sid path = some out) :
    x.liveAtPrepare peer = true ∧ p.stream = true ∧
    (t.role peer = "owner" ∨ ∃ i, Remote.permittedAt
      (x.bindings peer (GatewayApply.checked (definition symbol) (access x defaults) (values sid path)))
      action i (Remote.session out.scope.sid)) ∧
    out.scope.sid = sid ∧ p.args[0]? = some (.resolved (ref out.scope)) ∧
    p.args[1]? = some (.json (.str path)) ∧ p.args[2]? = some (.signal p.signal) ∧
    b.resolvePath out.scope.root path = some out.targetKey := by
  have resolved := (DescriptorRegistry.active_descriptor reg src action e mounted).trans (congrArg some stock)
  obtain ⟨live,stream,prepared,grant⟩ := gateway_session reg src t (access x defaults) (request peer sid path) h p
    (definition symbol) (values sid path) sid defaults [] resolved (validates_request symbol sid path)
    rfl rfl rfl rfl entered
  have args := arguments_to_ready s b stops sid path out h
    ⟨request peer sid path,definition symbol,values sid path⟩ p ref (lookup symbol)
    rfl rfl rfl rfl rfl rfl provider prepared ready
  exact ⟨live,stream,by rw [args.1]; exact grant,args⟩

end HarnessSecurity.WatchInvocation
