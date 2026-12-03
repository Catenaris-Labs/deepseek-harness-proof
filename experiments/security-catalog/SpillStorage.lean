import ToolCompletion
import «SpillProgram.types»

namespace HarnessSecurity.SpillStorage
open Lean Pure

def width (c : Char) : Nat := if c.toNat ≤ 65535 then 1 else 2
def units (s : String) := (s.toList.map width).sum
def price (s : String) := (units s + spDensity.toNat - 1) / spDensity.toNat + spOverhead.toNat

structure Request where
  owner : String
  tool : String
  callId : String
  label : String
  suggested : String
  content : String
  deriving BEq

def requestJson (r : Request) := Json.mkObj [
  ("owner",Json.mkObj [("sessionId",toJson r.owner)]),
  ("source",Json.mkObj [("kind",toJson "tool"),("toolName",toJson r.tool),("callId",toJson r.callId),("label",toJson r.label)]),
  ("suggestedName",toJson r.suggested),("content",toJson r.content)]

inductive Source | post (kind : String) (hasValue nested : Bool) | log
  deriving BEq
structure Input where
  origin : Source
  tool : String
  callId : String
  owner : Option String
  store : Bool
  cap : Nat
  body : List String
  replacement : Option (List String) := none

def display (i : Input) := match i.origin with
  | .log => i.body
  | .post .. => i.replacement.getD i.body

def eligible (i : Input) : Bool := match i.origin with
  | .log => true
  | .post kind hv nested => !(spBypass kind hv i.tool || spNested nested false)

/-- The text-only saveText boundary. The separate PTC log uses its sub-call ID. -/
def request (i : Input) : Option Request := do
  let texts := display i
  guard (eligible i && !spInline (texts.map price).sum i.cap)
  let owner ← i.owner
  guard i.store
  return ⟨owner,i.tool,i.callId,(match i.origin with | .log => "dispatch" | .post .. => "result"),
    i.tool ++ ".txt",String.join texts⟩

theorem save_iff (i : Input) :
    (request i).isSome = true ↔
      eligible i = true ∧ i.cap < ((display i).map price).sum ∧ i.owner.isSome = true ∧ i.store = true := by
  unfold request
  cases h : eligible i <;> cases ho : i.owner <;> cases hs : i.store <;>
    simp [spInline,guard]
  split <;> simp_all

theorem save_attributed (i : Input) (r : Request) (h : request i = some r) :
    some r.owner = i.owner ∧ r.tool = i.tool ∧ r.callId = i.callId ∧ r.content = String.join (display i) := by
  unfold request at h
  cases he : (eligible i && !spInline ((display i).map price).sum i.cap) <;>
    cases ho : i.owner <;> cases hs : i.store <;> simp [he,ho,hs,guard] at h
  subst r
  simp

theorem block_has_no_post_save (i : Input) (n v : Bool) :
    request {i with origin := .post "block" v n} = none := by simp [request,eligible,spBypass,guard]

theorem nested_text_has_no_post_save (i : Input) (k : String) (v : Bool) :
    request {i with origin := .post k v true} = none := by simp [request,eligible,spNested,guard]

theorem selected_content_only (i : Input) (x y : List String) (chosen : List String) (k : String) (v n : Bool) :
    request {i with origin := .post k v n, body := x, replacement := some chosen} =
    request {i with origin := .post k v n, body := y, replacement := some chosen} := rfl

def jsUnits (s : String) : List Nat := s.toList.flatMap fun ch =>
  let n := ch.toNat
  if n ≤ 65535 then [n] else [55296 + (n-65536)/1024,56320 + (n-65536)%1024]

private def digit (i : Fin 16) := "0123456789ABCDEF".toList[i.val]?.getD '0'
private def nib (n : Nat) : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
def literal (c : Char) := decide ('A' ≤ c ∧ c ≤ 'Z' ∨ 'a' ≤ c ∧ c ≤ 'z' ∨ '0' ≤ c ∧ c ≤ '9' ∨ c = '.' ∨ c = '_' ∨ c = '-')
def safe (c : Char) := literal c || c == '~'
private def escapeUnit (n : Nat) := ['~', digit (nib (n/4096)),digit (nib (n/256)),digit (nib (n/16)),digit (nib n)]
def segment (raw : List Nat) : String :=
  if raw = [] then "~" else if raw = [46] then "~002E" else if raw = [46,46] then "~002E~002E"
  else String.ofList <| raw.flatMap fun n => if literal (Char.ofNat n) then [Char.ofNat n] else escapeUnit n

theorem segment_alphabet (raw : List Nat) : ∀ c ∈ (segment raw).toList, safe c = true := by
  have hd : ∀ i : Fin 16, safe (digit i) = true := by decide
  unfold segment
  split <;> try decide
  split <;> try decide
  split <;> try decide
  intro c hc
  simp only [String.toList_ofList,List.mem_flatMap] at hc
  obtain ⟨n,_,hn⟩ := hc
  split at hn
  · rename_i hl
    simp only [List.mem_singleton] at hn
    simpa [hn,safe] using Or.inl (b := Char.ofNat n = '~') hl
  · simp only [escapeUnit,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with h|h|h|h|h <;> subst c <;> first | exact hd _ | decide

theorem segment_no_separator (raw : List Nat) (c : Char) (h : c ∈ (segment raw).toList) :
    c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ Char.ofNat 0 := by
  have hs := segment_alphabet raw c h
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> contradiction

/-- SHA-256 over Node's UTF-8 input and the six random bytes are host
    primitives. Their lowercase hex outputs are supplied to the model. -/
def directory (root digest : String) := root ++ "/" ++ spSessionDir ((digest.toList.take spHashDigits.toNat) |> String.ofList)
def location (root digest nonce suggested : String) :=
  directory root digest ++ "/" ++ nonce ++ "-" ++ segment (jsUnits suggested)

theorem basename_alphabet (nonce suggested : String)
    (hex : ∀ c ∈ nonce.toList, safe c = true) :
    ∀ c ∈ (nonce ++ "-" ++ segment (jsUnits suggested)).toList, safe c = true := by
  intro c hc
  simp only [String.toList_append,List.mem_append] at hc
  rcases hc with (hn|sep)|hs
  · exact hex c hn
  · change c ∈ ['-'] at sep
    simp only [List.mem_singleton] at sep
    subst c
    decide
  · exact segment_alphabet _ _ hs

structure Saved where
  locator : String
  bytes : Nat
  hint : String
  deriving BEq

inductive Event | mkdir (dir : String) (mode : Nat) | openFile (path flags : String) (mode : Nat)
  | write (path body : String) | close (path : String)
  deriving BEq

inductive Attempt | mkdirError (error : String) | openError (code diagnostic : String) | opened
structure Outcome where
  events : List Event
  result : Option (Except String Saved)

def writePlan (root : String) (sha : String → String) (nonce : String) (r : Request)
    (writeError closeError : Option String) : List Attempt → Outcome
  | [] => ⟨[],none⟩
  | step :: rest =>
    let d := directory root (sha r.owner)
    let path := location root (sha r.owner) nonce r.suggested
    let mkdir := Event.mkdir d spDirMode.toNat
    let opened := [mkdir,.openFile path spOpenFlag spFileMode.toNat]
    match step with
    | .mkdirError e => ⟨[mkdir],some (.error e)⟩
    | .openError code diagnostic =>
      if spRetry code then
        let further := writePlan root sha nonce r writeError closeError rest
        ⟨opened ++ further.events,further.result⟩
      else ⟨opened,some (.error diagnostic)⟩
    | .opened =>
      let result := match closeError <|> writeError with
        | some e => Except.error e
        | none => .ok ⟨path,r.content.utf8ByteSize,spHint⟩
      ⟨opened ++ [.write path r.content,.close path],some result⟩

theorem existing_file_no_write (root : String) (sha : String → String) (nonce : String) (r : Request)
    (diagnostic : String) (w c : Option String) (rest : List Attempt) :
    (writePlan root sha nonce r w c (.openError "EEXIST" diagnostic :: rest)).events =
      [.mkdir (directory root (sha r.owner)) 448,.openFile (location root (sha r.owner) nonce r.suggested) "wx" 384] := rfl

theorem retry_same_path (root : String) (sha : String → String) (nonce : String) (r : Request)
    (diagnostic : String) (w c : Option String) (rest : List Attempt) :
    (writePlan root sha nonce r w c (.openError "ENOENT" diagnostic :: rest)).result =
    (writePlan root sha nonce r w c rest).result := rfl

theorem opened_always_closes (root : String) (sha : String → String) (nonce : String) (r : Request)
    (w c : Option String) (rest : List Attempt) :
    (writePlan root sha nonce r w c (.opened :: rest)).events =
      [.mkdir (directory root (sha r.owner)) 448,.openFile (location root (sha r.owner) nonce r.suggested) "wx" 384,
       .write (location root (sha r.owner) nonce r.suggested) r.content,.close (location root (sha r.owner) nonce r.suggested)] := rfl

theorem successful_file_exact (root : String) (sha : String → String) (nonce : String) (r : Request)
    (w c : Option String) (steps : List Attempt) (s : Saved)
    (h : (writePlan root sha nonce r w c steps).result = some (.ok s)) :
    w = none ∧ c = none ∧ s = ⟨location root (sha r.owner) nonce r.suggested,r.content.utf8ByteSize,spHint⟩ := by
  induction steps with
  | nil => simp [writePlan] at h
  | cons step rest ih =>
    cases step with
    | mkdirError e => simp [writePlan] at h
    | openError code diagnostic => by_cases retry : spRetry code <;> simp [writePlan,retry] at h; exact ih h
    | opened =>
      cases c <;> cases w <;> simp [writePlan] at h
      subst s
      simp

theorem successful_owner_file (i : Input) (root : String) (sha : String → String) (nonce : String)
    (w c : Option String) (steps : List Attempt) (r : Request) (ref : Saved)
    (requested : request i = some r) (saved : (writePlan root sha nonce r w c steps).result = some (.ok ref)) :
    ∃ owner, i.owner = some owner ∧ ref.locator = location root (sha owner) nonce r.suggested ∧
      ref.bytes = (String.join (display i)).utf8ByteSize := by
  obtain ⟨owner,_,_,contents⟩ := save_attributed i r requested
  obtain ⟨_,_,rfl⟩ := successful_file_exact root sha nonce r w c steps ref saved
  exact ⟨r.owner,owner.symm,rfl,congrArg String.utf8ByteSize contents⟩

theorem directory_eq_iff (root a b : String) :
    directory root a = directory root b ↔ a.toList.take spHashDigits.toNat = b.toList.take spHashDigits.toNat := by
  simp [directory,spSessionDir]
  exact ⟨fun h => by simpa using congrArg String.toList h,congrArg String.ofList⟩

theorem same_hash_prefix_same_directory (root a b : String)
    (h : a.toList.take spHashDigits.toNat = b.toList.take spHashDigits.toNat) :
    directory root a = directory root b := by simp [directory,h]

end HarnessSecurity.SpillStorage
