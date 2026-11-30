import Unit3.Model

namespace Unit3.Rules

structure Effect where
  status : String
  ran : Bool
  deriving Lean.FromJson, BEq

structure Settlement where
  name : String
  code : Option String
  deriving Lean.FromJson, BEq

structure Observed where
  isError : Bool
  code : Option String
  programRan : Bool
  subs : List Effect
  policySaw : List String
  asked : List String
  guardSaw : List String
  starts : List String
  settles : List Settlement
  deriving Lean.FromJson

/-- One proposed child and its obligations under P3–P7. Binding is fixed at
program entry. Dispatch uses the current permission and the original registration. -/
structure Child where
  name : String
  bound : Bool
  started : Bool
  executable : Bool
  seesPolicy : Bool
  asks : Bool
  seesGuard : Bool
  performs : Bool
  code : Option String

private def obligations (i : PtcInput) (early : Bool) (tool : PT) (ix : Nat) : Child := Id.run do
  let name := match tool with | .echo => "echo" | .secret => "secret" | .ghost => "ghost"
  let bound := tool == .echo || (tool == .secret && !i.secretHidden)
  let started := bound && !(ix > 0 && i.midway == .abort)
  let executable := bound && !(tool == .echo && ix > 0 && (i.midway == .hideEcho || i.midway == .shadowEcho))
  let seesPolicy := started && (!early || executable)
  let asks := seesPolicy && tool == .echo && i.preEcho == .ask
  let denied := seesPolicy && tool == .echo && i.preEcho == .deny
  let seesGuard := seesPolicy && !denied && !(asks && !i.approval)
  let veto := seesGuard && tool == .echo && i.guardEcho
  let performs := seesGuard && !veto && executable
  let code := if denied then some "POLICY_DENIED"
              else if asks && !i.approval then some "APPROVAL_REJECTED"
              else if !veto && !executable then some "UNKNOWN_TOOL"
              else none
  return ⟨name,bound,started,executable,seesPolicy,asks,seesGuard,performs,code⟩

private def visited (children : List Child) (select : Child → Bool) : List String :=
  (children.filter select).map (fun c => c.name ++ "*")

def accepts (early : Bool) (i : PtcInput) (o : Observed) : Bool := Id.run do
  let program := i.direct == .runCode && i.preRunCode != .deny
  let rootPolicy := if i.direct == .runCode then ["run_code"]
                    else if i.direct == .ghost && !early then ["ghost"] else []
  let rootGuard := if program || i.direct == .ghost then rootPolicy else []
  let aborted := program && i.midway == .abort && i.program.length ≥ 2
  let resultCode := if i.direct != .runCode then some "UNKNOWN_TOOL"
                    else if !program then some "POLICY_DENIED"
                    else if aborted then some "ABORTED" else none
  if o.programRan != program || o.code != resultCode || o.isError != resultCode.isSome then return false
  let children := if program then i.program.zipIdx.map (fun (t,k) => obligations i early t k) else []
  let started := children.filter (·.started)
  let effects := children.map fun c =>
    (⟨if !c.bound then "unbound" else if c.performs then "ok" else "error", c.performs⟩ : Effect)
  return o.subs == effects &&
    o.policySaw == rootPolicy ++ visited children (·.seesPolicy) &&
    o.asked == visited children (·.asks) && o.guardSaw == rootGuard ++ visited children (·.seesGuard) &&
    o.starts == started.map (·.name) && o.settles == started.map (fun c => ⟨c.name,c.code⟩)

end Unit3.Rules
