import PiInvocation
import PiStockWriteData
import «PiStockWriteProgram.types»

namespace HarnessSecurity.PiStockWrite
open PiInvocation PiStockWriteData

/-- Node/platform operations sampled during path resolution. The normalization
options differ for the input and the selected working directory. -/
structure Paths where
  windows : Bool
  home : String
  windowsShellPath : String → String
  joinHome : String → String → String
  fileURL : String → Option String
  isAbsolute : String → Bool
  resolve : List String → String
  dirname : String → String

def unicodeSpace (c : Char) : Bool :=
  let n := c.toNat
  n == 0xa0 || (0x2000 ≤ n && n ≤ 0x200a) || n == 0x202f || n == 0x205f || n == 0x3000

def normalize (p : Paths) (toolInput : Bool) (s : String) : Option String := do
  let spaced := if toolInput then String.ofList (s.toList.map (fun c => if unicodeSpace c then ' ' else c)) else s
  let plain := if toolInput && spaced.startsWith "@" then (spaced.drop 1).toString else spaced
  let path := if p.windows then p.windowsShellPath plain else plain
  if path = "~" then return p.home
  if path.startsWith "~/" || (p.windows && path.startsWith "~\\") then
    return p.joinHome p.home (path.drop 2).toString
  if path.startsWith "file://" then p.fileURL path else some path

structure Args where
  path : String
  content : String

def target (p : Paths) (cwd ctx : String) (args : Args) : Option String := do
  let input ← normalize p true args.path
  let base ← normalize p false (Pure.piWriteCwd ctx cwd)
  return p.resolve (if p.isAbsolute input then [input] else [base,input])

inductive Resolution
  | canonical (key : String)
  | failed (object present hasCode : Bool) (code : String)
  deriving Repr

def queueKey (absolute : String) : Resolution → Option String
  | .canonical k => some k
  | .failed obj present hasCode code => if Pure.piWriteMissing obj present hasCode code then some absolute else none

structure IOState where
  poll : Nat → Bool
  mkdirReturned : Bool
  writeReturned : Bool

inductive Request
  | mkdir (path : String)
  | write (path content encoding : String)
  deriving Repr, DecidableEq, BEq

structure Result where
  requests : List Request := []
  ack : Option String := none
  deriving DecidableEq, BEq, Repr

def evaluate (p : Paths) (args : Args) (absolute : String) (io : IOState) : List Action → Result
  | [] => {}
  | .report msg :: _ => {ack := some (msg ++ args.path)}
  | .poll i :: tail => if Pure.piWriteAborted (io.poll i) then {} else evaluate p args absolute io tail
  | .mkdir :: tail =>
    let next := if io.mkdirReturned then evaluate p args absolute io tail else {}
    {next with requests := .mkdir (p.dirname absolute) :: next.requests}
  | .write :: tail =>
    let next := if io.writeReturned then evaluate p args absolute io tail else {}
    {next with requests := .write absolute args.content writeEncoding :: next.requests}

/-- realpath chooses the queue key. Once the preceding entry releases that key,
the callback retains the lexical target computed before queue registration. -/
def perform (p : Paths) (cwd ctx : String) (args : Args) (resolveQueue : String → Resolution)
    (turn : String → Bool) (io : IOState) : Result := Id.run do
  let some path := target p cwd ctx args | return {}
  let some key := queueKey (p.resolve [path]) (resolveQueue (p.resolve [path])) | return {}
  if turn key then return evaluate p args path io plan else return {}

theorem key_from_lookup (absolute : String) (r : Resolution) (k : String) :
    queueKey absolute r = some k ↔ r = .canonical k ∨
      (k = absolute ∧ ∃ code, r = .failed true true true code ∧ (code = "ENOENT" ∨ code = "ENOTDIR")) := by
  cases r with
  | canonical a => simp [queueKey]
  | failed obj present hasCode code =>
    cases obj <;> cases present <;> cases hasCode <;> simp [queueKey,Pure.piWriteMissing]
    grind

private theorem callback_write (p : Paths) (args : Args) (path : String) (io : IOState)
    (dest body enc : String) :
    Request.write dest body enc ∈ (evaluate p args path io plan).requests ↔
      io.poll 0 = false ∧ io.mkdirReturned = true ∧ io.poll 1 = false ∧
      dest = path ∧ body = args.content ∧ enc = "utf-8" := by
  cases a : io.poll 0 <;> cases b : io.mkdirReturned <;> cases c : io.poll 1 <;>
    cases d : io.writeReturned <;> cases e : io.poll 2 <;>
    simp [plan,evaluate,Pure.piWriteAborted,writeEncoding,a,b,c,d,e]

private theorem callback_ack (p : Paths) (args : Args) (path : String) (io : IOState) (msg : String) :
    (evaluate p args path io plan).ack = some msg ↔
      io.poll 0 = false ∧ io.mkdirReturned = true ∧ io.poll 1 = false ∧
      io.writeReturned = true ∧ io.poll 2 = false ∧ msg = "Successfully wrote to " ++ args.path := by
  cases a : io.poll 0 <;> cases b : io.mkdirReturned <;> cases c : io.poll 1 <;>
    cases d : io.writeReturned <;> cases e : io.poll 2 <;>
    simp [plan,evaluate,Pure.piWriteAborted,a,b,c,d,e,eq_comm]

theorem write_iff (p : Paths) (cwd ctx : String) (args : Args) (key : String → Resolution)
    (turn : String → Bool) (io : IOState) (dest data enc : String) :
    Request.write dest data enc ∈ (perform p cwd ctx args key turn io).requests ↔
      target p cwd ctx args = some dest ∧
      (∃ k, queueKey (p.resolve [dest]) (key (p.resolve [dest])) = some k ∧ turn k = true) ∧
      io.poll 0 = false ∧ io.mkdirReturned = true ∧ io.poll 1 = false ∧
      data = args.content ∧ enc = "utf-8" := by
  cases resolved : target p cwd ctx args with
  | none => simp [perform,resolved]
  | some path =>
    cases k : queueKey (p.resolve [path]) (key (p.resolve [path])) with
    | none => simp [perform,resolved,k]; rintro rfl; simp [k]
    | some name =>
      cases active : turn name <;> simp [perform,resolved,k,active,callback_write] <;> grind

theorem mkdir_iff (p : Paths) (cwd ctx : String) (args : Args) (key : String → Resolution)
    (turn : String → Bool) (io : IOState) (dir : String) :
    Request.mkdir dir ∈ (perform p cwd ctx args key turn io).requests ↔
      ∃ path k, target p cwd ctx args = some path ∧
        queueKey (p.resolve [path]) (key (p.resolve [path])) = some k ∧
        turn k = true ∧ io.poll 0 = false ∧ dir = p.dirname path := by
  cases resolved : target p cwd ctx args with
  | none => simp [perform,resolved]
  | some path =>
    cases got : queueKey (p.resolve [path]) (key (p.resolve [path])) with
    | none => simp [perform,resolved,got]
    | some name =>
      cases live : turn name <;> cases a : io.poll 0 <;> cases b : io.mkdirReturned <;>
        cases c : io.poll 1 <;> cases d : io.writeReturned <;> cases e : io.poll 2 <;>
        simp [perform,resolved,got,live,evaluate,plan,Pure.piWriteAborted,a,b,c,d,e]

theorem ack_iff (p : Paths) (cwd ctx : String) (args : Args) (key : String → Resolution)
    (turn : String → Bool) (io : IOState) (msg : String) :
    (perform p cwd ctx args key turn io).ack = some msg ↔
      ∃ path k, target p cwd ctx args = some path ∧
        queueKey (p.resolve [path]) (key (p.resolve [path])) = some k ∧ turn k = true ∧
        io.poll 0 = false ∧ io.mkdirReturned = true ∧ io.poll 1 = false ∧ io.writeReturned = true ∧
        io.poll 2 = false ∧ msg = "Successfully wrote to " ++ args.path := by
  cases resolved : target p cwd ctx args with
  | none => simp [perform,resolved]
  | some path =>
    cases k : queueKey (p.resolve [path]) (key (p.resolve [path])) with
    | none => simp [perform,resolved,k]
    | some name => cases active : turn name <;> simp [perform,resolved,k,active,callback_ack]

/-- Cancellation after Node returns changes the report while preserving the
two requests already issued on this invocation. -/
theorem abort_after_write (p : Paths) (cwd ctx : String) (args : Args) (key : String → Resolution)
    (turn : String → Bool) (path k : String) (resolved : target p cwd ctx args = some path)
    (chosen : queueKey (p.resolve [path]) (key (p.resolve [path])) = some k) (active : turn k = true) :
    let finished := perform p cwd ctx args key turn ⟨fun _ => false,true,true⟩
    let late := perform p cwd ctx args key turn ⟨fun i => i == 2,true,true⟩
    finished.requests = [.mkdir (p.dirname path),.write path args.content "utf-8"] ∧
    late.requests = finished.requests ∧ finished.ack = some ("Successfully wrote to " ++ args.path) ∧
    late.ack = none := by
  simp [perform,resolved,chosen,active,evaluate,plan,Pure.piWriteAborted,writeEncoding]

/-- The observation is the stock write definition in the session registry. A
decoder maps the validated argument object at entry to its path/content fields. -/
private def fromTools (route : PermissionEntry.PiRoute) (tools : List Tool)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat) (fields : Nat → Args)
    (p : Paths) (cwd ctx : String) (key : String → Resolution) (turn : String → Bool) (io : IOState) : Result :=
  match enter route tools call g code ready with
  | some e => if e.tool.name = "write" ∧ e.tool.definition = stock then perform p cwd ctx (fields e.args) key turn io else {}
  | none => {}

def dispatched (cfg : Config) (all : List Tool) (prior requested : List String) (route : PermissionEntry.PiRoute) :=
  fromTools route (loadout cfg (registry cfg all) prior requested)

/-- The nested runner reads the callable definitions at dispatch. A registered
    definition that replaced the builtin is outside this stock writer's trace. -/
def nestedDispatched (cfg : Config) (all : List Tool) (active : List String) :=
  fromTools .direct (nested cfg active (values cfg all))

private theorem request_entry (route : PermissionEntry.PiRoute) (tools : List Tool)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat) (fields : Nat → Args)
    (p : Paths) (cwd ctx : String) (key : String → Resolution) (turn : String → Bool) (io : IOState)
    (req : Request) (seen : req ∈ (fromTools route tools call g code ready stock fields p cwd ctx key turn io).requests) :
    ∃ (e : PiInvocation.Entry) (raw : Nat), enter route tools call g code ready = some e ∧
      call.name = "write" ∧ e.tool.definition = stock ∧ e.id = call.id ∧
      code.prepare e.tool call.raw = some raw ∧ code.validate e.tool raw = some e.args ∧
      g.aborted = false ∧ (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      ∃ dest, target p cwd ctx (fields e.args) = some dest ∧
        (req = .mkdir (p.dirname dest) ∨ req = .write dest (fields e.args).content "utf-8") := by
  unfold fromTools at seen
  split at seen
  · rename_i e hit
    split at seen
    · rename_i original
      obtain ⟨sel,⟨raw,prepared,checked⟩,id,aborted,hook,_,_⟩ := (enter_iff ..).mp hit
      have named : e.tool.name = call.name := by simpa [selection] using List.find?_some sel
      refine ⟨e,raw,hit,named.symm.trans original.1,original.2,id,prepared,checked,aborted,hook,?_⟩
      cases req with
      | mkdir dir =>
        obtain ⟨dest,_,path,_,_,_,eq⟩ := (mkdir_iff ..).mp seen
        exact ⟨dest,path,Or.inl (congrArg Request.mkdir eq)⟩
      | write dest data encoding =>
        obtain ⟨path,_,_,_,_,rfl,rfl⟩ := (write_iff ..).mp seen
        exact ⟨dest,path,Or.inr rfl⟩
    · simp at seen
  · simp at seen

theorem effect_authority (cfg : Config) (all : List Tool) (prior requested : List String)
    (route : PermissionEntry.PiRoute) (call : Call) (g : Gates) (code : Codec) (ready : Bool)
    (stock : Nat) (fields : Nat → Args) (p : Paths) (cwd ctx : String) (key : String → Resolution)
    (turn : String → Bool) (io : IOState) (req : Request)
    (seen : req ∈
      (dispatched cfg all prior requested route call g code ready stock fields p cwd ctx key turn io).requests) :
    ∃ (e : PiInvocation.Entry) (raw : Nat), call.name = "write" ∧ call.name ∈ requested ∧
      canActivate cfg (registry cfg all) call.name = true ∧ registry cfg all call.name = some e.tool ∧
      e.tool.definition = stock ∧ e.id = call.id ∧ code.prepare e.tool call.raw = some raw ∧
      code.validate e.tool raw = some e.args ∧ g.aborted = false ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      ∃ dest, target p cwd ctx (fields e.args) = some dest ∧
        (req = .mkdir (p.dirname dest) ∨ req = .write dest (fields e.args).content "utf-8") := by
  obtain ⟨e,raw,hit,name,rest⟩ := request_entry route _ call g code ready stock fields p cwd ctx key turn io req seen
  obtain ⟨requestedOk,active,reg⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ hit
  exact ⟨e,raw,name,requestedOk,active,reg,rest⟩

theorem nested_effect_authority (cfg : Config) (all : List Tool) (active : List String)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat) (fields : Nat → Args)
    (p : Paths) (cwd ctx : String) (key : String → Resolution) (turn : String → Bool) (io : IOState)
    (req : Request) (seen : req ∈
      (nestedDispatched cfg all active call g code ready stock fields p cwd ctx key turn io).requests) :
    ∃ (e : PiInvocation.Entry) (raw : Nat), call.name = "write" ∧
      Pure.piCallable (cfg.exposure call.name) (active.contains call.name) = true ∧
      registry cfg all call.name = some e.tool ∧ e.tool.definition = stock ∧ e.id = call.id ∧
      code.prepare e.tool call.raw = some raw ∧ code.validate e.tool raw = some e.args ∧
      g.aborted = false ∧ (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      ∃ dest, target p cwd ctx (fields e.args) = some dest ∧
        (req = .mkdir (p.dirname dest) ∨ req = .write dest (fields e.args).content "utf-8") := by
  obtain ⟨e,raw,hit,name,rest⟩ := request_entry .direct _ call g code ready stock fields p cwd ctx key turn io req seen
  obtain ⟨callable,reg⟩ := nested_enter_authority _ _ _ _ _ _ _ _ hit
  exact ⟨e,raw,name,callable,reg,rest⟩

/-- A final veto on this nested call excludes even the preparatory mkdir. -/
theorem nested_veto_excludes_requests (cfg : Config) (all : List Tool) (active : List String)
    (call : Call) (g : Gates) (code : Codec) (ready : Bool) (stock : Nat) (fields : Nat → Args)
    (p : Paths) (cwd ctx : String) (key : String → Resolution) (turn : String → Bool) (io : IOState)
    (hook : g.hook = true) (veto : g.blocked = true) :
    (nestedDispatched cfg all active call g code ready stock fields p cwd ctx key turn io).requests = [] := by
  cases trace : (nestedDispatched cfg all active call g code ready stock fields p cwd ctx key turn io).requests with
  | nil => rfl
  | cons req rest =>
    have seen : req ∈ (nestedDispatched cfg all active call g code ready stock fields p cwd ctx key turn io).requests := by
      simp [trace]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pass,_⟩ :=
      nested_effect_authority cfg all active call g code ready stock fields p cwd ctx key turn io req seen
    have impossible := (pass hook).2.2.symm.trans veto
    contradiction

end HarnessSecurity.PiStockWrite
