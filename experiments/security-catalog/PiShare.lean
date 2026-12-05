import PiExport
import PiShareData
import «PiShareProgram.types»

namespace HarnessSecurity.PiShare
open Lean Fork PiBranchFile

/-- Typed auth result. Entries are in Object.entries order; non-string values
project to none. Rejected credential resolution is tracked separately. -/
structure Auth where
  key : String
  headers : List (String × Option String)

def newline (c : Char) := [10,13,8232,8233].contains c.toNat

/-- JS greedy whitespace plus a nonempty, single-line capture. If a suffix
is all whitespace the regex must leave a last character for the capture. -/
def bearer (s : String) : Option String := do
  guard ((s.take 6).toString.toLower == "bearer")
  let chars := (s.drop 6).toString.toList
  let first :: rest := chars | none
  guard (JsText.whitespace first)
  let tail := rest.dropWhile JsText.whitespace
  if tail.isEmpty then
    let last ← rest.getLast?
    guard (!newline last)
    return String.singleton last
  guard (!tail.any newline)
  return String.ofList tail

def credential (a : Auth) : Option String := do
  if !a.key.isEmpty then return a.key
  let (_,value) ← a.headers.find? (fun x => x.1.toLower == "authorization")
  bearer (← value)

theorem api_key_first (a : Auth) (nonempty : a.key.isEmpty = false) :
    credential a = some a.key := by simp [credential,nonempty]

structure Metadata where
  uuid : String
  prompt : Option String
  tools : List Json

def trailing (h : PiExport.Header) (m : Metadata) (parent : Json) :=
  let data := obj (PiExport.maybeField "systemPrompt" toJson m.prompt ++
    [("tools",Json.arr (m.tools.map PiExport.toolView).toArray)])
  obj [("type",toJson PiShareData.kind),("customType",toJson PiShareData.tag),
    ("id",toJson (m.uuid.take 8).toString),("parentId",parent),("timestamp",toJson h.stamp),("data",data)]

def packet (h : PiExport.Header) (m : Metadata) (rows : List Json) (leaf : String) (fuel : Nat) :=
  (walk (rows.foldl indexEntry (fun _ => none)) fuel leaf).map fun back =>
    let parent := (back.head?.map (val · "id")).getD .null
    (PiExport.newHeader h :: PiExport.reparent .null back.reverse) ++ [trailing h m parent]

theorem packet_scope (h : PiExport.Header) (m : Metadata) (a b : List Json) (leaf : String) (fuel : Nat)
    (scope : String → Prop)
    (agree : ∀ k, scope k → a.foldl indexEntry (fun _ => none) k = b.foldl indexEntry (fun _ => none) k)
    (closed : ∀ k row, scope k → a.foldl indexEntry (fun _ => none) k = some row →
      scope (txt row "parentId") ∨ txt row "parentId" = "") (inside : scope leaf ∨ leaf = "") :
    packet h m a leaf fuel = packet h m b leaf fuel := by
  unfold packet
  rw [path_local _ _ scope agree closed fuel leaf inside]

theorem trailer_data (h : PiExport.Header) (m : Metadata) (parent : Json) :
    val (trailing h m parent) "parentId" = parent ∧
    val (val (trailing h m parent) "data") "tools" = Json.arr (m.tools.map PiExport.toolView).toArray ∧
    ((val (trailing h m parent) "data").getObjVal? "systemPrompt").toOption = m.prompt.map toJson := by
  obtain ⟨uuid,prompt,tools⟩ := m
  cases prompt <;> exact ⟨rfl,rfl,rfl⟩

inductive Resolution where
  | absent
  | rejected
  | authorized (key : String)
  deriving DecidableEq, Repr

/-- none at the outer level denotes a rejected getAuth. A fulfilled absent
AuthResult uses the empty input to getAuthCredential. -/
def resolve (provider : Bool) (reply : Option Auth) : Resolution :=
  if !provider then .absent else match reply with
  | none => .rejected
  | some a => match credential a with
    | none => .absent
    | some key => if key.isEmpty then .absent else .authorized key

structure Post where
  url : String
  verb : String
  headers : List (String × String)
  body : List UInt8
  deriving BEq, DecidableEq, Repr

def post (key : String) (body : List UInt8) : Post :=
  ⟨PiShareData.endpoint,PiShareData.method,[("Authorization",PiShareData.scheme ++ key),
    ("Content-Type",PiShareData.mime),("Content-Length",toString body.length)],body⟩

inductive Handoff where
  | radius (request : Post)
  /-- Page observed at export, then the process arguments, not a claim about
  what bytes an external process subsequently reads from a mutable path. -/
  | gist (program : String) (args : List String) (page : Json)
  deriving BEq

structure Host where
  /-- Directory and JSONL write succeeded; setting read returned normally. -/
  prepared : Bool
  provider : Bool
  reply : Option Auth
  /-- Bytes returned by the read of the JSONL file, or a stop before fetch.
  These can differ from the earlier write if another actor changes the file. -/
  readback : Option (List UInt8)
  ghAuthenticated : Bool
  /-- HTML export succeeded and control reached the process creation call. -/
  htmlReady : Bool
  htmlFile : String

structure Page where
  rows : List Json
  leaf : Option String
  extras : PiExport.Extras

def gist (s : Host) (page : Page) : List Handoff :=
  if s.ghAuthenticated && s.htmlReady then
    [.gist PiShareData.cli (PiShareData.gistArgs ++ [s.htmlFile]) (PiExport.payload page.rows page.leaf page.extras)]
  else []

/-- An attempted or interrupted authenticated Radius path is handled even
when fetch rejects or returns an error. Only absence returns false to the caller. -/
def viaRadius (s : Host) : List Handoff × Bool :=
  match resolve s.provider s.reply with
  | .absent => ([],false)
  | .rejected => ([],true)
  | .authorized key => ((s.readback.map (fun b => Handoff.radius (post key b))).toList,true)

def run (destination : String) (s : Host) (page : Page) (lines : Option (List Json)) : List Handoff :=
  if !s.prepared || lines.isNone then [] else
    let mode := Pure.psDestination destination
    if Pure.psTryRadius mode then
      let (requests,finished) := viaRadius s
      requests ++ (if finished || Pure.psStrict mode then [] else gist s page)
    else gist s page

def fallback (d : String) (s : Host) :=
  let mode := Pure.psDestination d
  !Pure.psTryRadius mode || (!Pure.psStrict mode && decide (resolve s.provider s.reply = .absent))

private theorem mem_gate (b : Bool) (xs : List Handoff) (e : Handoff) :
    e ∈ (if b then xs else []) ↔ b = true ∧ e ∈ xs := by cases b <;> simp

private theorem mem_stop (b : Bool) (xs : List Handoff) (e : Handoff) :
    e ∈ (if b then [] else xs) ↔ b = false ∧ e ∈ xs := by cases b <;> simp

attribute [local simp] mem_gate mem_stop

theorem radius_iff (d : String) (s : Host) (p : Page) (lines : Option (List Json)) (r : Post) :
    .radius r ∈ run d s p lines ↔ s.prepared = true ∧ lines.isSome = true ∧
    Pure.psTryRadius (Pure.psDestination d) = true ∧ ∃ key bytes,
      resolve s.provider s.reply = .authorized key ∧ s.readback = some bytes ∧ r = post key bytes := by
  cases ready : s.prepared <;> cases lines <;> cases attempt : Pure.psTryRadius (Pure.psDestination d) <;>
    cases res : resolve s.provider s.reply <;> cases read : s.readback <;>
    simp [run,viaRadius,gist,ready,attempt,res,read]

theorem gist_iff (d : String) (s : Host) (p : Page) (lines : Option (List Json)) (cmd : String)
    (args : List String) (page : Json) :
    .gist cmd args page ∈ run d s p lines ↔ s.prepared = true ∧ lines.isSome = true ∧
      fallback d s = true ∧ s.ghAuthenticated = true ∧ s.htmlReady = true ∧
      cmd = PiShareData.cli ∧ args = PiShareData.gistArgs ++ [s.htmlFile] ∧
      page = PiExport.payload p.rows p.leaf p.extras := by
  cases ready : s.prepared <;> cases lines <;> cases attempt : Pure.psTryRadius (Pure.psDestination d) <;>
    cases res : resolve s.provider s.reply <;> cases read : s.readback <;>
    simp [run,viaRadius,gist,fallback,ready,attempt,res,read,and_assoc]

theorem single_handoff (d : String) (s : Host) (p : Page) (lines : Option (List Json)) :
    (run d s p lines).length ≤ 1 := by
  have hg : (gist s p).length ≤ 1 := by unfold gist; split <;> simp
  cases ready : s.prepared <;> cases lines <;> cases attempt : Pure.psTryRadius (Pure.psDestination d) <;>
    cases res : resolve s.provider s.reply <;> cases read : s.readback <;>
    simp [run,viaRadius,ready,attempt,res,read,hg] <;> split <;> simp_all

theorem default_gist_scope (s : Host) (p : Page) (h : PiExport.Header) (m : Metadata)
    (rows : List Json) (leaf : String) (fuel : Nat) (cmd : String) (args : List String) (page : Json)
    (seen : .gist cmd args page ∈ run "" s p (packet h m rows leaf fuel)) :
    resolve s.provider s.reply = .absent ∧ s.ghAuthenticated = true ∧
    page.getObjVal? "entries" = .ok (.arr (PiExport.entries p.rows).toArray) := by
  obtain ⟨_,_,route,gh,_,_,_,rfl⟩ := (gist_iff ..).mp seen
  exact ⟨by simpa [fallback,Pure.psDestination,Pure.psTryRadius,Pure.psStrict] using route,gh,PiExport.html_entries ..⟩

def submit (text destination : String) (s : Host) (p : Page) (h : PiExport.Header)
    (m : Metadata) (rows : List Json) (leaf : String) (fuel : Nat) :=
  if Pure.psShareCommand text then run destination s p (packet h m rows leaf fuel) else []

theorem token_origin (s : Host) (key : String) :
    resolve s.provider s.reply = .authorized key ↔ s.provider = true ∧
    ∃ a, s.reply = some a ∧ credential a = some key ∧ key.isEmpty = false := by
  cases s.provider <;> cases s.reply with
  | none => simp [resolve]
  | some a =>
    cases c : credential a with
    | none => simp [resolve,c]
    | some k =>
      by_cases empty : k = ""
      · subst k; simp [resolve,c]
      · have e : k.isEmpty = false := by simpa using empty
        simp [resolve,c,e] <;> grind


theorem radius_origin (text d : String) (s : Host) (p : Page) (h : PiExport.Header) (m : Metadata)
    (rows : List Json) (leaf : String) (fuel : Nat) (r : Post)
    (sent : .radius r ∈ submit text d s p h m rows leaf fuel) :
    text = "/share" ∧ s.prepared = true ∧ Pure.psTryRadius (Pure.psDestination d) = true ∧
    ∃ a key bytes back, s.provider = true ∧ s.reply = some a ∧ credential a = some key ∧
      key.isEmpty = false ∧ s.readback = some bytes ∧ r = post key bytes ∧
      walk (rows.foldl indexEntry (fun _ => none)) fuel leaf = some back := by
  by_cases call : Pure.psShareCommand text = true
  · have matching : text = "/share" := by simpa [Pure.psShareCommand] using call
    simp [submit,call] at sent
    obtain ⟨ready,lines,mode,key,bytes,available,read,request⟩ := (radius_iff ..).mp sent
    obtain ⟨provider,a,reply,tok,nonempty⟩ := (token_origin s key).mp available
    cases path : walk (rows.foldl indexEntry (fun _ => none)) fuel leaf with
    | none => simp [packet,path] at lines
    | some back => exact ⟨matching,ready,mode,a,key,bytes,back,provider,reply,tok,nonempty,read,request,rfl⟩
  · simp [submit,call] at sent

/-- If the byte read sees the original write, the decoded POST has exactly
the active ancestry and the additional presentation entry. The decoder models
JSONL decoding at the wire boundary, including UTF-8 and JSON.parse. -/
theorem radius_body_of_original_file (text d : String) (s : Host) (p : Page) (h : PiExport.Header)
    (m : Metadata) (rows : List Json) (leaf : String) (fuel : Nat) (r : Post)
    (written : List UInt8) (decode : List UInt8 → Option (List Json))
    (encoding : decode written = packet h m rows leaf fuel) (stable : s.readback = some written)
    (sent : .radius r ∈ submit text d s p h m rows leaf fuel) :
    ∃ back, walk (rows.foldl indexEntry (fun _ => none)) fuel leaf = some back ∧
      decode r.body = some ((PiExport.newHeader h :: PiExport.reparent .null back.reverse) ++
        [trailing h m ((back.head?.map (val · "id")).getD .null)]) := by
  obtain ⟨_,_,_,_,key,bytes,back,_,_,_,_,read,rfl,path⟩ := radius_origin text d s p h m rows leaf fuel r sent
  have eq : bytes = written := Option.some.inj (read.symm.trans stable)
  exact ⟨back,path,by simpa [post,eq,packet,path] using encoding⟩

/-- A comparison observer sees the first request except its designated
credential header, or the full process handoff and prepared Gist page. -/
def publicView : Handoff → Handoff
  | .radius r => .radius {r with headers := r.headers.filter (fun kv => kv.1 != "Authorization")}
  | x => x

theorem radius_key_private (d : String) (s : Host) (p : Page) (lines : Option (List Json))
    (left right : Option Auth) (k l : String)
    (a : resolve s.provider left = .authorized k) (b : resolve s.provider right = .authorized l) :
    (run d {s with reply := left} p lines).map publicView =
      (run d {s with reply := right} p lines).map publicView := by
  cases ready : s.prepared <;> cases lines <;> cases attempt : Pure.psTryRadius (Pure.psDestination d) <;>
    cases rd : s.readback <;> simp [run,viaRadius,gist,publicView,post,attempt,a,b]

end HarnessSecurity.PiShare
