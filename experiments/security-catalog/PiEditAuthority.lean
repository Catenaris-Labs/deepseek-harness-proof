import PiStockRead
import PiEditMatch

namespace HarnessSecurity.PiEditAuthority
open PiInvocation PiEditSplice

structure Args where
  path : String
  edits : List PiEditMatch.Edit

inductive Request
  | access (path : String)
  | read (path : String)
  | write (path : String) (content : Units)
  deriving BEq, DecidableEq

/-- read returns the BOM and UTF-16 content obtained by decoding the buffer
    from this path. The two write observations distinguish issue and return. -/
structure Host where
  resolveKey : String → PiStockWrite.Resolution
  turn : String → Bool
  poll : Nat → Bool
  accessible : String → Bool
  read : String → Option (Units × Units)
  nfkc : Units → Units
  diffReturned : Bool
  writeReturned : Bool
  editsAtMatch : List PiEditMatch.Edit → List PiEditMatch.Edit

def callback (host : Host) (args : Args) (path : String) : List Request := Id.run do
  if host.poll 0 then return []
  if !host.accessible path || host.poll 1 then return [.access path]
  let reads := [Request.access path, .read path]
  let some (bom,raw) := host.read path | return reads
  if host.poll 2 then return reads
  let result := PiEditMatch.afterRead host.nfkc raw bom (host.editsAtMatch args.edits) path args.path
    host.diffReturned (host.poll 3) host.writeReturned (host.poll 4)
  return reads ++ result.request.toList.map (fun (dest,text) => .write dest text)

def run (p : PiStockWrite.Paths) (cwd ctx : String) (host : Host) (args : Args) : List Request := Id.run do
  if args.edits.isEmpty then return []
  let some path := PiStockWrite.target p cwd ctx ⟨args.path,""⟩ | return []
  let absolute := p.resolve [path]
  let some key := PiStockWrite.queueKey absolute (host.resolveKey absolute) | return []
  if host.turn key then return callback host args path else return []

/-- A hook can modify the validated object. A failed second validation in
    validateEditInput is represented by a missing field projection. -/
def dispatched (cfg : Config) (all : List Tool) (origin : PiStockRead.Origin)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat)
    (fields : Nat → Option Args) (p : PiStockWrite.Paths) (cwd ctx : String) (host : Host) : List Request := Id.run do
  let (route,tools) := PiStockRead.sourceTools cfg all origin
  let some e := enter route tools call g code ready | return []
  if e.tool.name != "edit" || e.tool.definition != stock then return []
  let some args := fields e.args | return []
  return run p cwd ctx host args

def permittedName (cfg : Config) (all : List Tool) (name : String) : PiStockRead.Origin → Prop
  | .model _ _ names => name ∈ names ∧ canActivate cfg (registry cfg all) name = true
  | .nested names => Pure.piCallable (cfg.exposure name) (names.contains name) = true

def Request.path : Request → String
  | .access path | .read path | .write path _ => path

private theorem write_target (host : Host) (raw bom : Units) (args : Args) (path dest : String) (text : Units)
    (hit : (PiEditMatch.afterRead host.nfkc raw bom (host.editsAtMatch args.edits) path args.path host.diffReturned
      (host.poll 3) host.writeReturned (host.poll 4)).request = some (dest,text)) : dest = path := by
  cases empty : (host.editsAtMatch args.edits).isEmpty with
  | true => simp [PiEditMatch.afterRead,empty] at hit
  | false =>
    cases plan : PiEditMatch.plan (PiEditMatch.fuzzy host.nfkc) (norm raw) (host.editsAtMatch args.edits) with
    | none => simp [PiEditMatch.afterRead,empty,plan] at hit
    | some d =>
      cases diff : host.diffReturned <;> cases poll : host.poll 3 <;>
        simp_all [PiEditMatch.afterRead,finish]

theorem callback_target (host : Host) (args : Args) (path : String) (req : Request)
    (seen : req ∈ callback host args path) : req.path = path := by
  cases first : host.poll 0 with
  | true => simp [callback,first] at seen
  | false =>
    by_cases failed : (!host.accessible path || host.poll 1) = true
    · exact congrArg Request.path (show req = .access path by simpa [callback,first,failed] using seen)
    · cases read : host.read path with
      | none => simp [callback,first,failed,read] at seen; rcases seen with rfl | rfl <;> rfl
      | some data =>
        obtain ⟨bom,raw⟩ := data
        cases later : host.poll 2 with
        | true => simp [callback,first,failed,read,later] at seen; rcases seen with rfl | rfl <;> rfl
        | false =>
          cases pending : (PiEditMatch.afterRead host.nfkc raw bom (host.editsAtMatch args.edits) path args.path host.diffReturned
              (host.poll 3) host.writeReturned (host.poll 4)).request with
          | none =>
            simp [callback,first,failed,read,later,pending] at seen
            rcases seen with rfl | rfl <;> rfl
          | some pair =>
            obtain ⟨dest,text⟩ := pair
            simp [callback,first,failed,read,later,pending] at seen
            rcases seen with rfl | rfl | rfl
            · rfl
            · rfl
            · exact write_target host raw bom args path dest text pending

theorem request_authority (cfg : Config) (all : List Tool) (origin : PiStockRead.Origin)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat)
    (fields : Nat → Option Args) (p : PiStockWrite.Paths) (cwd ctx : String) (host : Host) (req : Request)
    (seen : req ∈ dispatched cfg all origin call g code ready stock fields p cwd ctx host) :
    ∃ (e : PiInvocation.Entry) (raw : Nat) (args : Args) (path key : String),
      call.name = "edit" ∧ registry cfg all call.name = some e.tool ∧
      permittedName cfg all call.name origin ∧
      e.tool.definition = stock ∧ e.id = call.id ∧ code.prepare e.tool call.raw = some raw ∧
      code.validate e.tool raw = some e.args ∧ fields e.args = some args ∧ ready = true ∧ g.aborted = false ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      args.edits.isEmpty = false ∧ PiStockWrite.target p cwd ctx ⟨args.path,""⟩ = some path ∧
      PiStockWrite.queueKey (p.resolve [path]) (host.resolveKey (p.resolve [path])) = some key ∧
      host.turn key = true ∧ req.path = path ∧ req ∈ callback host args path := by
  cases atEntry : enter (PiStockRead.sourceTools cfg all origin).1 (PiStockRead.sourceTools cfg all origin).2 call g code ready with
  | none => simp [dispatched,atEntry] at seen
  | some e =>
    have auth : registry cfg all call.name = some e.tool ∧
        permittedName cfg all call.name origin := by
      cases origin with
      | model route prior names =>
        obtain ⟨inList,active,reg⟩ := model_enter_authority cfg all prior names route call g code ready e atEntry
        exact ⟨reg,inList,active⟩
      | nested names =>
        obtain ⟨allowed,reg⟩ := nested_enter_authority cfg all names call g code ready e atEntry
        exact ⟨reg,allowed⟩
    obtain ⟨sel,⟨raw,prep,valid⟩,id,notAborted,gate,_,contextReady⟩ := (enter_iff ..).mp atEntry
    have named : e.tool.name = call.name := by simpa [selection] using List.find?_some sel
    by_cases original : e.tool.name = "edit" ∧ e.tool.definition = stock
    · cases data : fields e.args with
      | none => simp [dispatched,atEntry,original.1,original.2,data] at seen
      | some args =>
        have requests : req ∈ run p cwd ctx host args := by
          simpa [dispatched,atEntry,original.1,original.2,data] using seen
        cases empty : args.edits.isEmpty with
        | true => simp [run,empty] at requests
        | false =>
          cases dest : PiStockWrite.target p cwd ctx ⟨args.path,""⟩ with
          | none => simp [run,empty,dest] at requests
          | some path =>
            cases queue : PiStockWrite.queueKey (p.resolve [path]) (host.resolveKey (p.resolve [path])) with
            | none => simp [run,empty,dest,queue] at requests
            | some key =>
              cases turn : host.turn key with
              | false => simp [run,empty,dest,queue,turn] at requests
              | true =>
                have inCallback : req ∈ callback host args path := by
                  simpa [run,empty,dest,queue,turn] using requests
                exact ⟨e,raw,args,path,key,named.symm.trans original.1,auth.1,auth.2,original.2,id,prep,valid,
                  data,contextReady,notAborted,gate,empty,dest,queue,turn,callback_target host args path req inCallback,inCallback⟩
    · by_cases name : e.tool.name = "edit"
      · have other : e.tool.definition ≠ stock := fun eq => original ⟨name,eq⟩
        simp [dispatched,atEntry,name,other] at seen
      · simp [dispatched,atEntry,name] at seen

/-- A final refusal excludes the stock edit's access probe, read, and write. -/
theorem veto_excludes_file_requests (cfg : Config) (all : List Tool) (origin : PiStockRead.Origin)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat)
    (fields : Nat → Option Args) (p : PiStockWrite.Paths) (cwd ctx : String) (host : Host)
    (hook : g.hook = true) (veto : g.blocked = true) :
    dispatched cfg all origin call g code ready stock fields p cwd ctx host = [] := by
  cases trace : dispatched cfg all origin call g code ready stock fields p cwd ctx host with
  | nil => rfl
  | cons req rest =>
    have seen : req ∈ dispatched cfg all origin call g code ready stock fields p cwd ctx host := by simp [trace]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pass,_⟩ :=
      request_authority cfg all origin call g code ready stock fields p cwd ctx host req seen
    have impossible := (pass hook).2.2.symm.trans veto
    contradiction

end HarnessSecurity.PiEditAuthority
