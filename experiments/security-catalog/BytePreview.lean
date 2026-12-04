import WatchScope
import «BytePreviewProgram.types»

namespace HarnessSecurity.BytePreview
open Pure

abbrev Bytes := List UInt8
abbrev Chunks := List Bytes

structure Stat where
  kind : String
  version : String
  size : Option Nat
  deriving DecidableEq, Repr

/-- Separate the API's preliminary lstat and stat from the provider's own
    regular-file stat and from the subsequent contents of the opened stream. -/
structure Fs where
  rootOK : String → Bool
  lstat : String → String → Option String
  resolve : String → String → Option String
  stat : String → Option Stat
  regularSize : String → Option Nat
  /-- On successful completion Node supplies chunks from the inclusive
      [start,last] of this target. none includes read failure and cancellation. -/
  stream : String → Nat → Nat → Option Chunks

def locate (fs : Fs) (root path : String) : Option (String × Stat) := do
  guard (!path.isEmpty && fs.rootOK root)
  guard (fs.lstat root path == some "file")
  let key ← fs.resolve root path
  let info ← fs.stat key
  guard (info.kind == "file")
  return (key,info)

theorem locate_iff (fs : Fs) (root path key : String) (info : Stat) :
    locate fs root path = some (key,info) ↔ path ≠ "" ∧ fs.rootOK root = true ∧
      fs.lstat root path = some "file" ∧ fs.resolve root path = some key ∧ fs.stat key = some info ∧
      info.kind = "file" := by
  simp [locate,guard,Option.bind_eq_some_iff]
  grind

/-- Numbers have passed the JS safe-integer and minimum checks. An absent
    range selects a whole read, distinct from a range with both fields absent. -/
inductive Plan where
  | whole
  | window (offset length : Nat)
  deriving DecidableEq, Repr

def plan (cap : Nat) (range : Option (Option Nat × Option Nat)) : Option Plan := do
  match range with
  | none => return .whole
  | some (o,n) =>
    let start := o.getD 0
    let len := n.getD cap
    guard (len > 0 && !bpBadSum start len && !bpBadLength len cap)
    return .window start len

/-- The input adapter separates missing fields and non-safe JS numbers from
    safe integer values. This is the boundary of Number.isSafeInteger. -/
inductive Field where
  | absent
  | unsafeNumber
  | integer (value : Int)
  deriving DecidableEq

def checked (minimum : Nat) : Field → Option (Option Nat)
  | .absent => some none
  | .unsafeNumber => none
  | .integer i => if minimum ≤ i ∧ i ≤ 9007199254740991 then some (some i.toNat) else none

def wireWindow (cap : Nat) (offset length : Field) : Option Plan := do
  let o ← checked 0 offset
  let n ← checked 1 length
  plan cap (some (o,n))

theorem window_plan (cap off len : Nat) (range : Option (Option Nat × Option Nat)) :
    plan cap range = some (.window off len) ↔
    ∃ o n, range = some (o,n) ∧ off = o.getD 0 ∧ len = n.getD cap ∧
      0 < len ∧ off + len ≤ 9007199254740991 ∧ len ≤ cap := by
  cases range with
  | none => simp [plan]
  | some pair =>
    rcases pair with ⟨o,n⟩
    simp [plan,guard,bpBadSum,bpBadLength]
    split <;> simp_all <;> omega

theorem wire_window_iff (cap off len : Nat) (offset length : Field) :
    wireWindow cap offset length = some (.window off len) ↔
      ∃ o n, checked 0 offset = some o ∧ checked 1 length = some n ∧
        off = o.getD 0 ∧ len = n.getD cap ∧ 0 < len ∧ off + len ≤ 9007199254740991 ∧ len ≤ cap := by
  cases ho : checked 0 offset <;> cases hn : checked 1 length <;>
    simp [wireWindow,ho,hn,window_plan]

def collect (limit : Nat) : Nat → Chunks → Option Bytes
  | _, [] => some []
  | used, chunk :: rest => do
    let next := used + chunk.length
    guard (!bpOver next limit)
    let tail ← collect limit next rest
    return chunk ++ tail

theorem collect_iff (limit used : Nat) (initial : used ≤ limit) (cs : Chunks) (bs : Bytes) :
    collect limit used cs = some bs ↔ used + cs.flatten.length ≤ limit ∧ bs = cs.flatten := by
  induction cs generalizing used bs with
  | nil => simp [collect,initial]
  | cons chunk rest ih =>
    by_cases room : used + chunk.length ≤ limit
    · have fits : bpOver (used + chunk.length : Nat) limit = false := by simp [bpOver]; omega
      simp only [collect,fits]
      simp [Option.bind_eq_some_iff,ih _ room,Nat.add_assoc]
      grind
    · have over : bpOver (used + chunk.length : Nat) limit = true := by simp [bpOver]; omega
      simp only [collect,over]
      simp
      omega

def readLocal (fs : Fs) (cap : Nat) (key : String) (p : Plan) : Option Bytes := do
  let size ← fs.regularSize key
  match p with
  | .whole =>
    guard (!bpStatOver size cap)
    let cs ← fs.stream key 0 cap
    collect cap 0 cs
  | .window off len =>
    if len = 0 then return []
    let cs ← fs.stream key off (bpEnd off len).toNat
    return cs.flatten

theorem whole_iff (fs : Fs) (cap : Nat) (key : String) (bs : Bytes) :
    readLocal fs cap key .whole = some bs ↔
    ∃ size cs, fs.regularSize key = some size ∧ size ≤ cap ∧ fs.stream key 0 cap = some cs ∧
      bs = cs.flatten ∧ bs.length ≤ cap := by
  cases hsize : fs.regularSize key with
  | none => simp [readLocal,hsize]
  | some size =>
    by_cases fits : size ≤ cap
    · cases hc : fs.stream key 0 cap with
      | none => simp [readLocal,hsize,hc,bpStatOver]
      | some cs =>
        simp [readLocal,hsize,hc,bpStatOver,fits,collect_iff]
        constructor <;> rintro ⟨a,b⟩
        · subst bs; exact ⟨rfl,by simpa using a⟩
        · subst bs; exact ⟨by simpa using b,rfl⟩
    · simp [readLocal,hsize,bpStatOver,fits,guard]

theorem window_iff (fs : Fs) (cap off len : Nat) (positive : 0 < len) (key : String) (bs : Bytes) :
    readLocal fs cap key (.window off len) = some bs ↔
    ∃ size cs, fs.regularSize key = some size ∧ fs.stream key off (off + len - 1) = some cs ∧ bs = cs.flatten := by
  have endEq : (bpEnd off len).toNat = off + len - 1 := by simp [bpEnd]; omega
  simp [readLocal,Nat.ne_of_gt positive,Option.bind_eq_some_iff,endEq]
  grind

structure Report where
  key : String
  version : String
  size : Option Nat
  offset : Nat
  bytes : Bytes
  eof : Bool
  deriving DecidableEq, Repr

def report (key : String) (st : Stat) (p : Plan) (bs : Bytes) : Report :=
  match p with
  | .whole => ⟨key,st.version,st.size,0,bs,true⟩
  | .window off len =>
    let eof := match st.size with
      | none => bpShort bs.length len
      | some size => bpAtEnd off bs.length size
    ⟨key,st.version,st.size,off,bs,eof⟩

/-- The base-file option uses the same locateFile before path resolution.
    The input adapter validates and normalizes the relative spelling, and
    node:path resolves it against the selected base target's parent. -/
structure Paths where
  relative : String → Option String
  fromParent : String → String → Option String

def selectedPath (paths : Paths) (fs : Fs) (root path : String) (base : Option String) : Option String := do
  match base with
  | none => return path
  | some file =>
    let rel ← paths.relative path
    let (key,_) ← locate fs root file
    paths.fromParent key rel

theorem base_path_iff (paths : Paths) (fs : Fs) (root base path out : String) :
    selectedPath paths fs root path (some base) = some out ↔
    ∃ rel key st, paths.relative path = some rel ∧ locate fs root base = some (key,st) ∧
      paths.fromParent key rel = some out := by
  simp [selectedPath,Option.bind_eq_some_iff]

def preview (s : WatchScope.Store) (fs : Fs) (paths : Paths) (cap wholeCap : Nat) (sid path : String)
    (base : Option String) (range : Option (Option Nat × Option Nat)) : Option Report := do
  let scope ← WatchScope.scopeOf s sid
  let p ← plan cap range
  let resolved ← selectedPath paths fs scope.root path base
  let (key,st) ← locate fs scope.root resolved
  let bs ← readLocal fs wholeCap key p
  return report key st p bs

theorem preview_iff (s : WatchScope.Store) (fs : Fs) (paths : Paths) (cap wholeCap : Nat) (sid path : String)
    (base : Option String) (range : Option (Option Nat × Option Nat)) (out : Report) :
    preview s fs paths cap wholeCap sid path base range = some out ↔
    ∃ scope p resolved key st bs, WatchScope.scopeOf s sid = some scope ∧ scope.sid = sid ∧
      plan cap range = some p ∧ selectedPath paths fs scope.root path base = some resolved ∧
      locate fs scope.root resolved = some (key,st) ∧ readLocal fs wholeCap key p = some bs ∧
      out = report key st p bs := by
  conv_lhs => simp [preview,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,hq,p,hp,res,hr,key,st,hl,bs,hb,hout⟩
    exact ⟨q,p,res,key,st,bs,hq,((WatchScope.scope_iff ..).1 hq).1,hp,hr,hl,hb,hout.symm⟩
  · rintro ⟨q,p,res,key,st,bs,hq,_,hp,hr,hl,hb,hout⟩
    exact ⟨q,hq,p,hp,res,hr,key,st,hl,bs,hb,hout.symm⟩

/-- Stable-content interpretation of the Node stream contract. Chunk sizes
    and the stat-size observation are independent of the contents. -/
def fromFile (bytes : Bytes) (off len : Nat) := (bytes.drop off).take len

/-- When the stream sees a stable byte sequence, the one extra byte requested
    by the whole-file branch makes any post-stat growth beyond the cap fail. -/
theorem stable_whole (fs : Fs) (cap : Nat) (key : String) (observed : Nat)
    (content out : Bytes) (cs : Chunks)
    (stat : fs.regularSize key = some observed) (stream : fs.stream key 0 cap = some cs)
    (native : cs.flatten = content.take (cap+1)) :
    readLocal fs cap key .whole = some out ↔ observed ≤ cap ∧ content.length ≤ cap ∧ out = content := by
  rw [whole_iff]
  simp [stat,stream,native]
  by_cases small : content.length ≤ cap
  · have le : content.length ≤ cap+1 := by omega
    simp [List.take_of_length_le le,small]
    rintro _ rfl
    exact small
  · intro _
    constructor
    · rintro ⟨rfl,bound⟩
      simp at bound
      omega
    · simp [small]

theorem window_report (key : String) (st : Stat) (off len : Nat) (bs : Bytes) :
    (report key st (.window off len) bs).eof = true ↔
    (st.size = none ∧ bs.length < len) ∨ ∃ n, st.size = some n ∧ n ≤ off + bs.length := by
  cases h : st.size <;> simp [report,h,bpShort,bpAtEnd]
  omega

theorem range_disclosure (fs : Fs) (cap off len : Nat) (key : String) (content bs : Bytes)
    (positive : 0 < len) (ok : readLocal fs cap key (.window off len) = some bs)
    (native : ∀ cs, fs.stream key off (off + len - 1) = some cs → cs.flatten = fromFile content off len) :
    bs = fromFile content off len ∧ bs.length ≤ len := by
  obtain ⟨_,cs,_,seen,rfl⟩ := (window_iff _ _ _ _ positive _ _).1 ok
  have eq := native cs seen
  exact ⟨eq,by rw [eq]; simp [fromFile]⟩

/-- The complete-file bound is enforced in the provider loop. For a range
    read Node's start/end contract supplies the bound even under mutation. -/
theorem response_cap (s : WatchScope.Store) (fs : Fs) (paths : Paths) (cap wholeCap : Nat) (sid path : String)
    (base : Option String) (range : Option (Option Nat × Option Nat)) (out : Report)
    (ok : preview s fs paths cap wholeCap sid path base range = some out)
    (bounded : ∀ key off len cs, 0 < len → fs.stream key off (off + len - 1) = some cs → cs.flatten.length ≤ len) :
    out.bytes.length ≤ (if range.isSome then cap else wholeCap) := by
  obtain ⟨_,p,_,key,_,bs,_,_,valid,_,_,read,rfl⟩ := (preview_iff ..).1 ok
  cases p with
  | whole =>
    obtain ⟨_,_,_,_,_,_,hb⟩ := (whole_iff ..).1 read
    cases range with
    | none => exact hb
    | some pair =>
      rcases pair with ⟨o,n⟩
      simp [plan,guard] at valid
      split at valid <;> simp_all
  | window off len =>
    obtain ⟨o,n,rfl,_,_,pos,_,capOK⟩ := (window_plan ..).1 valid
    obtain ⟨_,cs,_,stream,eq⟩ := (window_iff _ _ _ _ pos _ _).1 read
    exact eq ▸ Nat.le_trans (bounded key off len cs pos stream) capOK

/-- For successful local range reads with equal public metadata, contents
    outside the returned window have no effect on the entire response. -/
theorem range_noninterference (a b : Fs) (cap off len : Nat) (key : String) (st : Stat)
    (first second left right : Bytes) (pos : 0 < len)
    (ha : readLocal a cap key (.window off len) = some left)
    (hb : readLocal b cap key (.window off len) = some right)
    (sa : ∀ cs, a.stream key off (off + len - 1) = some cs → cs.flatten = fromFile first off len)
    (sb : ∀ cs, b.stream key off (off + len - 1) = some cs → cs.flatten = fromFile second off len)
    (same : fromFile first off len = fromFile second off len) :
    report key st (.window off len) left = report key st (.window off len) right := by
  rw [(range_disclosure _ _ _ _ _ _ _ pos ha sa).1,
    (range_disclosure _ _ _ _ _ _ _ pos hb sb).1,same]

/-- Observable fields of a successful default multipart reply. The outer
    server-response and request ID are fixed for the comparison. data is null
    in JSON; the bytes appear under the indicated attachment path. -/
structure Wire where
  absolutePath : String
  version : String
  size : Option Nat
  offset : Nat
  eof : Bool
  attachmentPath : List String
  part : String
  payload : Bytes
  deriving DecidableEq, Repr

def pack (r : Report) : Wire :=
  ⟨r.key,r.version,r.size,r.offset,r.eof,["data"],"bytes-0",r.bytes⟩

/-- A Uint8Array view copies its elements when passed to new Uint8Array(view).
    The surrounding bytes in its backing allocation can vary arbitrarily. -/
theorem view_copy (before contents after : Bytes) :
    fromFile (before ++ contents ++ after) before.length contents.length = contents := by
  simp [fromFile,List.append_assoc]

theorem attachment_cap (s : WatchScope.Store) (fs : Fs) (paths : Paths) (cap wholeCap : Nat)
    (sid path : String) (base : Option String) (range : Option (Option Nat × Option Nat)) (out : Report)
    (ok : preview s fs paths cap wholeCap sid path base range = some out)
    (bounded : ∀ key off len cs, 0 < len → fs.stream key off (off + len - 1) = some cs → cs.flatten.length ≤ len) :
    (pack out).payload.length ≤ (if range.isSome then cap else wholeCap) :=
  response_cap s fs paths cap wholeCap sid path base range out ok bounded

theorem same_window_same_wire (a b : Fs) (cap off len : Nat) (key : String) (st : Stat)
    (first second left right : Bytes) (pos : 0 < len)
    (ha : readLocal a cap key (.window off len) = some left)
    (hb : readLocal b cap key (.window off len) = some right)
    (sa : ∀ cs, a.stream key off (off + len - 1) = some cs → cs.flatten = fromFile first off len)
    (sb : ∀ cs, b.stream key off (off + len - 1) = some cs → cs.flatten = fromFile second off len)
    (same : fromFile first off len = fromFile second off len) :
    pack (report key st (.window off len) left) = pack (report key st (.window off len) right) :=
  congrArg pack (range_noninterference a b cap off len key st first second left right pos ha hb sa sb same)

end HarnessSecurity.BytePreview
