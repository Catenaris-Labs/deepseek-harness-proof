import PiStockWrite
import PiStockReadData
import «PiStockReadProgram.types»

namespace HarnessSecurity.PiStockRead
open PiInvocation PiStockReadData

private def screenshotChars : List Char → List Char
  | ' ' :: a :: b :: '.' :: rest =>
    (if (a == 'A' || a == 'a' || a == 'P' || a == 'p') && (b == 'M' || b == 'm')
       then Char.ofNat 0x202f :: a :: b :: '.' :: screenshotChars rest
       else ' ' :: screenshotChars (a :: b :: '.' :: rest))
  | c :: rest => c :: screenshotChars rest
  | [] => []

def spellings (nfd : String → String) (base : String) : List String :=
  let variants := names (fun s => String.ofList (screenshotChars s.toList)) nfd (fun s => s.replace "'" "’") base
  base :: (variants.drop 1).filter (fun v => v != base)

abbrev Probe := String × Nat

/-- Index counts actual F_OK requests. Distinct probes of an identical name
may return different results when the filesystem changes. -/
def scan (existsAt : Probe → Bool) : List Probe → List Probe × Option String
  | [] => ([],none)
  | p :: ps =>
    if existsAt p then ([p],some p.1) else
      let (tried,selected) := scan existsAt ps
      (p :: tried,selected)

theorem selected_first (existsAt : Probe → Bool) (xs : List Probe) (name : String) :
    (scan existsAt xs).2 = some name ↔ ∃ before p after, xs = before ++ p :: after ∧
      (∀ q ∈ before, existsAt q = false) ∧ existsAt p = true ∧ p.1 = name ∧
      (scan existsAt xs).1 = before ++ [p] := by
  induction xs with
  | nil => simp [scan]
  | cons p ps ih =>
    cases h : existsAt p with
    | true =>
      simp only [scan,h,ite_true,Option.some.injEq]
      constructor
      · intro eq
        exact ⟨[],p,ps,rfl,by simp,h,eq,rfl⟩
      · rintro ⟨before,q,after,shape,miss,_,eq,_⟩
        cases before with
        | nil => simp_all
        | cons x xs => simp at shape; simp_all
    | false =>
      simp only [scan,h,Bool.false_eq_true,ite_false]
      constructor
      · intro found
        obtain ⟨before,q,after,shape,miss,hit,nameEq,tried⟩ := ih.mp found
        exact ⟨p::before,q,after,by simp [shape],by simp_all,hit,nameEq,by simp [tried]⟩
      · rintro ⟨before,q,after,shape,miss,hit,nameEq,tried⟩
        cases before with
        | nil => simp_all
        | cons x xs =>
          simp only [List.cons_append,List.cons.injEq] at shape tried
          apply ih.mpr
          exact ⟨xs,q,after,shape.2,fun a ha => miss a (by simp [ha]),hit,nameEq,tried.2⟩

theorem no_match (existsAt : Probe → Bool) (xs : List Probe) :
    (scan existsAt xs).2 = none ↔ ∀ q ∈ xs, existsAt q = false := by
  induction xs with
  | nil => simp [scan]
  | cons p ps ih => cases h : existsAt p <;> simp [scan,h,ih]

theorem scan_local (a b : Probe → Bool) (xs : List Probe)
    (same : ∀ q ∈ (scan a xs).1, a q = b q) : scan b xs = scan a xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases hit : a p with
    | true =>
      have bp := same p (by simp [scan,hit])
      simp [scan,hit,← bp]
    | false =>
      have bp := same p (by simp [scan,hit])
      have rest := ih (fun q h => same q (by simp [scan,hit,h]))
      simp [scan,hit,← bp,rest]

structure Range where
  offsetAbsent : Bool
  offsetInteger : Bool
  limitAbsent : Bool
  limitInteger : Bool
  limitNonnegative : Bool

def streamable (r : Range) :=
  Pure.piReadStream r.offsetAbsent r.offsetInteger r.limitAbsent r.limitInteger r.limitNonnegative

inductive Op
  | probe (path : String)
  | readable (path : String)
  | openHeader (path : String)
  | header (handle offset count : Nat)
  | close (handle : Nat)
  | whole (path : String)
  | openText (path : String)
  | stat (handle : Nat)
  | stream (handle : Nat) (inclusiveEnd : Option Nat)
  deriving DecidableEq, BEq, Repr

structure Device where
  afterResolveAbort : Bool
  readable : Bool
  afterAccessAbort : Bool
  sniffHandle : Option Nat
  /-- Bytes actually returned by the header read, absent on rejection. -/
  header : Option (List UInt8)
  sniffClosed : Bool
  textHandle : Option Nat
  stat : Option (Bool × Nat)

def readText (d : Device) (name : String) : List Op :=
  [.openText name] ++ match d.textHandle with
  | none => []
  | some h => [.stat h] ++ (match d.stat with
      | none => []
      | some (regular,size) => [.stream h (if Pure.piReadBounded regular size then some (size-1) else none)]) ++ [.close h]

def afterHeader (classify : List UInt8 → Bool) (r : Range) (name : String) (d : Device) : List Op :=
  match d.header with
  | none => []
  | some bytes =>
    if !d.sniffClosed then []
    else if classify (bytes.take headerSize) || !(streamable r) then [.whole name] else readText d name

def accessFile (classify : List UInt8 → Bool) (r : Range) (name : String) (d : Device) : List Op :=
  if d.afterResolveAbort then [] else
    [.readable name] ++ if !d.readable || d.afterAccessAbort then [] else
      [.openHeader name] ++ match d.sniffHandle with
      | none => []
      | some h => [.header h 0 headerSize,.close h] ++ afterHeader classify r name d

structure Env where
  nfd : String → String
  existsAt : Probe → Bool
  device : String → Device
  image : List UInt8 → Bool

def checkedPath (p : PiStockWrite.Paths) (cwd ctx spelling : String) :=
  PiStockWrite.target p cwd ctx ⟨spelling,""⟩

def selected (env : Env) (base : String) :=
  let ps := scan env.existsAt (spellings env.nfd base).zipIdx
  (ps.1,ps.2.getD base)

/-- Completed or rejected host operations. On a still-open stream an
observer can see a prefix of this trace; cleanup means a close request. -/
def run (p : PiStockWrite.Paths) (env : Env) (cwd ctx spelling : String) (r : Range) (initialAbort : Bool) :=
  if initialAbort then [] else match checkedPath p cwd ctx spelling with
  | none => []
  | some base =>
    let (probes,name) := selected env base
    probes.map (fun q => Op.probe q.1) ++ accessFile env.image r name (env.device name)

private theorem text_named (d : Device) (s t : String) :
    (.openText t ∈ readText d s ↔ t = s) ∧ .whole t ∉ readText d s := by
  cases h : d.textHandle with
  | none => simp [readText,h]
  | some f => cases stat : d.stat <;> simp [readText,h,stat]

private theorem header_named (classify : List UInt8 → Bool) (r : Range) (s t : String) (d : Device) :
    (.whole t ∈ afterHeader classify r s d ∨ .openText t ∈ afterHeader classify r s d) ↔
      t = s ∧ d.header.isSome = true ∧ d.sniffClosed = true := by
  cases h : d.header with
  | none => simp [afterHeader,h]
  | some bytes =>
    cases c : d.sniffClosed <;> cases b : classify (bytes.take headerSize) || !(streamable r) <;>
      simp [afterHeader,h,c,b,(text_named d s t).1,(text_named d s t).2]

theorem file_read_iff (classify : List UInt8 → Bool) (r : Range) (name path : String) (d : Device) :
    (.whole path ∈ accessFile classify r name d ∨ .openText path ∈ accessFile classify r name d) ↔
    path = name ∧ d.afterResolveAbort = false ∧ d.readable = true ∧ d.afterAccessAbort = false ∧
      d.sniffHandle.isSome = true ∧ d.header.isSome = true ∧ d.sniffClosed = true := by
  cases a : d.afterResolveAbort <;> cases b : d.readable <;> cases c : d.afterAccessAbort <;>
    cases h : d.sniffHandle <;> simp [accessFile,a,b,c,h,header_named]

theorem read_origin (p : PiStockWrite.Paths) (env : Env) (cwd ctx input : String) (r : Range) (abort : Bool)
    (path : String) (seen : .whole path ∈ run p env cwd ctx input r abort ∨ .openText path ∈ run p env cwd ctx input r abort) :
    ∃ base, checkedPath p cwd ctx input = some base ∧ path = (selected env base).2 ∧
      (env.device path).readable = true ∧ abort = false := by
  cases abort <;> simp only [run,Bool.false_eq_true,ite_false,ite_true,List.not_mem_nil,or_self] at seen
  · cases h : checkedPath p cwd ctx input with
    | none => simp [h] at seen
    | some base =>
      simp [h,List.mem_map] at seen
      obtain ⟨eq,_,readable,_⟩ := (file_read_iff ..).mp seen
      exact ⟨base,rfl,eq,eq ▸ readable,rfl⟩

theorem trace_local (p : PiStockWrite.Paths) (left right : Env) (cwd ctx input : String) (r : Range)
    (abort : Bool) (base : String) (pathOk : checkedPath p cwd ctx input = some base)
    (names : left.nfd = right.nfd) (classifier : left.image = right.image)
    (probes : ∀ q ∈ (selected left base).1, left.existsAt q = right.existsAt q)
    (source : right.device (selected left base).2 = left.device (selected left base).2) :
    run p right cwd ctx input r abort = run p left cwd ctx input r abort := by
  have scanEq := scan_local left.existsAt right.existsAt (spellings left.nfd base).zipIdx probes
  have pick : selected right base = selected left base := by simp [selected,← names,scanEq]
  simp [run,pathOk,pick,source,classifier]


theorem header_request_iff (classify : List UInt8 → Bool) (r : Range) (name : String) (d : Device)
    (h pos count : Nat) : .header h pos count ∈ accessFile classify r name d ↔
    d.afterResolveAbort = false ∧ d.readable = true ∧ d.afterAccessAbort = false ∧
    d.sniffHandle = some h ∧ pos = 0 ∧ count = 4100 := by
  have never : .header h pos count ∉ readText d name := by
    cases t : d.textHandle <;> cases m : d.stat <;> simp [readText,t,m]
  have noMore : .header h pos count ∉ afterHeader classify r name d := by
    cases header : d.header with
    | none => simp [afterHeader,header]
    | some bytes =>
      cases c : d.sniffClosed <;> cases b : classify (bytes.take headerSize) || !(streamable r) <;>
        simp [afterHeader,header,c,b,never]
  cases a : d.afterResolveAbort <;> cases b : d.readable <;> cases c : d.afterAccessAbort <;>
    cases k : d.sniffHandle <;> simp [accessFile,a,b,c,k,noMore,headerSize,eq_comm]

theorem stream_request_iff (classify : List UInt8 → Bool) (r : Range) (name : String) (d : Device)
    (h : Nat) (bound : Option Nat) : .stream h bound ∈ accessFile classify r name d ↔
    d.afterResolveAbort = false ∧ d.readable = true ∧ d.afterAccessAbort = false ∧ d.sniffHandle.isSome = true ∧
    d.sniffClosed = true ∧ (∃ bytes, d.header = some bytes ∧ classify (bytes.take headerSize) = false) ∧
    streamable r = true ∧ d.textHandle = some h ∧
    ∃ regular size, d.stat = some (regular,size) ∧ bound = (if regular && size > 0 then some (size-1) else none) := by
  have text : .stream h bound ∈ readText d name ↔ d.textHandle = some h ∧
      ∃ regular size, d.stat = some (regular,size) ∧ bound = (if regular && size > 0 then some (size-1) else none) := by
    cases k : d.textHandle with
    | none => simp [readText,k]
    | some f =>
      cases statReply : d.stat with
      | none => simp [readText,k,statReply]
      | some info =>
        obtain ⟨regular,size⟩ := info
        cases regular <;> cases size <;> simp [readText,k,statReply,Pure.piReadBounded] <;> grind
  have next : .stream h bound ∈ afterHeader classify r name d ↔ d.sniffClosed = true ∧
      (∃ bytes, d.header = some bytes ∧ classify (bytes.take headerSize) = false) ∧
      streamable r = true ∧ .stream h bound ∈ readText d name := by
    cases header : d.header with
    | none => simp [afterHeader,header]
    | some bytes =>
      cases ok : d.sniffClosed <;> cases img : classify (bytes.take headerSize) <;> cases mode : streamable r <;>
        simp [afterHeader,header,ok,img,mode]
  cases a : d.afterResolveAbort <;> cases b : d.readable <;> cases c : d.afterAccessAbort <;>
    cases k : d.sniffHandle <;> simp [accessFile,a,b,c,k,next,text]

inductive Origin
  | model (route : PermissionEntry.PiRoute) (prior requested : List String)
  | nested (active : List String)

def sourceTools (cfg : Config) (all : List Tool) : Origin → PermissionEntry.PiRoute × List Tool
  | .model route prior requested => (route,loadout cfg (registry cfg all) prior requested)
  | .nested active => (.direct,nested cfg active (values cfg all))

def dispatched (cfg : Config) (all : List Tool) (origin : Origin) (call : Call) (g : Gates)
    (code : Codec) (ctxReady : Bool) (stock : Nat) (fields : Nat → String × Range)
    (p : PiStockWrite.Paths) (env : Env) (cwd ctx : String) (initialAbort : Bool) : List Op := Id.run do
  let (route,tools) := sourceTools cfg all origin
  let some e := enter route tools call g code ctxReady | return []
  if e.tool.name = "read" ∧ e.tool.definition = stock then
    let (path,r) := fields e.args
    return run p env cwd ctx path r initialAbort
  return []

theorem effect_authority (cfg : Config) (all : List Tool) (origin : Origin) (call : Call) (g : Gates)
    (code : Codec) (ctxReady : Bool) (stock : Nat) (fields : Nat → String × Range)
    (p : PiStockWrite.Paths) (env : Env) (cwd ctx : String) (initialAbort : Bool) (op : Op)
    (seen : op ∈ dispatched cfg all origin call g code ctxReady stock fields p env cwd ctx initialAbort) :
    ∃ (e : PiInvocation.Entry) (pre : Nat), call.name = "read" ∧ registry cfg all call.name = some e.tool ∧
      (match origin with
       | .model _ _ requested => call.name ∈ requested ∧ canActivate cfg (registry cfg all) call.name = true
       | .nested active => Pure.piCallable (cfg.exposure call.name) (active.contains call.name) = true) ∧
      e.tool.definition = stock ∧ e.id = call.id ∧ code.prepare e.tool call.raw = some pre ∧
      code.validate e.tool pre = some e.args ∧ g.aborted = false ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      op ∈ run p env cwd ctx (fields e.args).1 (fields e.args).2 initialAbort := by
  cases origin with
  | model route prior requested =>
    cases hit : enter route (loadout cfg (registry cfg all) prior requested) call g code ctxReady with
    | none => simp [dispatched,sourceTools,hit] at seen
    | some e =>
      by_cases original : e.tool.name = "read" ∧ e.tool.definition = stock
      · obtain ⟨req,active,reg⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ hit
        obtain ⟨sel,⟨pre,prepared,checked⟩,id,aborted,hook,_,_⟩ := (enter_iff ..).mp hit
        have named : e.tool.name = call.name := by simpa [selection] using List.find?_some sel
        exact ⟨e,pre,named.symm.trans original.1,reg,⟨req,active⟩,original.2,id,prepared,checked,aborted,hook,
          by simpa [dispatched,sourceTools,hit,original] using seen⟩
      · simp [dispatched,sourceTools,hit,original] at seen
  | nested active =>
    cases hit : enter .direct (nested cfg active (values cfg all)) call g code ctxReady with
    | none => simp [dispatched,sourceTools,hit] at seen
    | some e =>
      by_cases original : e.tool.name = "read" ∧ e.tool.definition = stock
      · obtain ⟨callable,reg⟩ := nested_enter_authority _ _ _ _ _ _ _ _ hit
        obtain ⟨sel,⟨pre,prepared,checked⟩,id,aborted,hook,_,_⟩ := (enter_iff ..).mp hit
        have named : e.tool.name = call.name := by simpa [selection] using List.find?_some sel
        exact ⟨e,pre,named.symm.trans original.1,reg,callable,original.2,id,prepared,checked,aborted,hook,
          by simpa [dispatched,sourceTools,hit,original] using seen⟩
      · simp [dispatched,sourceTools,hit,original] at seen

/-- Link authorization, the checked arguments, and the actual name used in
the second open or whole-file request for the same invocation. -/
theorem dispatched_read_origin (cfg : Config) (all : List Tool) (origin : Origin) (call : Call) (g : Gates)
    (code : Codec) (ctxReady : Bool) (stock : Nat) (fields : Nat → String × Range)
    (p : PiStockWrite.Paths) (env : Env) (cwd ctx : String) (abort : Bool) (op : Op) (path : String)
    (seen : op ∈ dispatched cfg all origin call g code ctxReady stock fields p env cwd ctx abort)
    (body : op = .whole path ∨ op = .openText path) :
    ∃ (e : PiInvocation.Entry) (pre : Nat) (base : String), call.name = "read" ∧ registry cfg all call.name = some e.tool ∧
      e.tool.definition = stock ∧ e.id = call.id ∧ code.prepare e.tool call.raw = some pre ∧
      code.validate e.tool pre = some e.args ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      checkedPath p cwd ctx (fields e.args).1 = some base ∧ path = (selected env base).2 ∧
      (env.device path).readable = true := by
  obtain ⟨e,pre,name,registered,_,stockId,id,prep,valid,_,gate,trace⟩ := effect_authority cfg all origin call g code ctxReady stock fields p env cwd ctx abort op seen
  have io : .whole path ∈ run p env cwd ctx (fields e.args).1 (fields e.args).2 abort ∨
      .openText path ∈ run p env cwd ctx (fields e.args).1 (fields e.args).2 abort := by
    rcases body with rfl | rfl
    · exact Or.inl trace
    · exact Or.inr trace
  obtain ⟨base,resolved,picked,readable,_⟩ := read_origin p env cwd ctx _ _ abort path io
  exact ⟨e,pre,base,name,registered,stockId,id,prep,valid,gate,resolved,picked,readable⟩

end HarnessSecurity.PiStockRead
