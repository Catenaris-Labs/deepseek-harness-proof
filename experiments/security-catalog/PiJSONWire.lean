import PiJSONNumber
import PiBody
import «PiWireProgram.types»

namespace HarnessSecurity.PiJSONWire
open PiBody PiResponses PiRotation PiOAuth PiRedirect PiDeepSeek Pure

private def hex (d : Nat) : Char := Char.ofNat (if d < 10 then 48+d else 87+d)

def escapeChar (c : Char) : String :=
  match c.toNat with
  | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 12 => "\\f" | 13 => "\\r"
  | 34 => "\\\"" | 92 => "\\\\"
  | n => if n < 32 then String.ofList ['\\','u','0','0',hex (n/16),hex (n%16)] else String.singleton c

def hexBytes (bytes : ByteArray) : String :=
  String.ofList (bytes.data.toList.flatMap (fun b => [hex (b.toNat/16),hex (b.toNat%16)]))

def quote (s : String) := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- Ordinary own array-index properties precede all other enumerable strings.
    The upper endpoint and padded decimal spellings are ordinary string keys. -/
def index (key : String) : Option Nat := do
  let n ← key.toNat?
  guard (n < 4294967295 && key == toString n)
  return n

private def inOrder (a b : String × String) : Bool :=
  match index a.1, index b.1 with
  | some x,some y => x ≤ y
  | none,some _ => false
  | _,_ => true

private theorem order_trans (a b c : String × String) : inOrder a b → inOrder b c → inOrder a c := by
  cases ha : index a.1 <;> cases hb : index b.1 <;> cases hc : index c.1 <;>
    simp [inOrder,ha,hb,hc]
  omega

private theorem order_total (a b : String × String) : inOrder a b || inOrder b a := by
  cases ha : index a.1 <;> cases hb : index b.1 <;> simp [inOrder,ha,hb]
  omega

def sortedFields (fs : List (String × String)) := fs.mergeSort inOrder

theorem ordinary_pair_order (a b : String × String) (fs : List (String × String))
    (aOrd : index a.1 = none) (bOrd : index b.1 = none) (earlier : [a,b].Sublist fs) :
    [a,b].Sublist (sortedFields fs) :=
  List.pair_sublist_mergeSort order_trans order_total (by simp [inOrder,aOrd,bOrd]) earlier

theorem sorted_indices (fs : List (String × String)) :
    (sortedFields fs).Pairwise (fun a b => match index a.1,index b.1 with
      | some x,some y => x ≤ y | none,some _ => False | _,_ => True) := by
  apply List.Pairwise.imp _ (List.pairwise_mergeSort order_trans order_total fs)
  intro a b h
  cases ha : index a.1 <;> cases hb : index b.1 <;> simp_all [inOrder]

def objectText (members : List (String × String)) : String :=
  let sorted := sortedFields members
  "{" ++ String.intercalate "," (sorted.map fun p => quote p.1 ++ ":" ++ p.2) ++ "}"

/- Finite, acyclic plain records over Unicode scalar strings and finite
    Numbers. At array positions undefined contributes null. -/
mutual
  def text : Value → String
    | .undef | .null => "null"
    | .bool b => if b then "true" else "false"
    | .str s => quote s
    | .num n => PiJSONNumber.number n
    | .arr xs => "[" ++ String.intercalate "," (elements xs) ++ "]"
    | .obj fields => objectText (members fields)
  termination_by v => sizeOf v

  def elements : List Value → List String
    | [] => []
    | x::xs => text x :: elements xs
  termination_by xs => sizeOf xs

  def members : List (String × Value) → List (String × String)
    | [] => []
    | (k,x)::xs => match x with
      | .undef => members xs
      | v => (k,text v) :: members xs
  termination_by xs => sizeOf xs
end

def stringify : Value → Option String
  | .undef => none
  | v => some (text v)

theorem source_record_encoded (ops : PublicOps) (r : Request) (opts : Value) :
    ∃ fields, sourceRecord ops r opts = .obj fields ∧
      stringify (sourceRecord ops r opts) = some (objectText (members fields)) := by
  refine ⟨_,rfl,?_⟩
  simp only [sourceRecord,record,buildParams,stringify,text]

theorem object_omits_undefined (key : String) (fs : List (String × Value)) :
    text (.obj ((key,.undef)::fs)) = text (.obj fs) := by simp [text,members]

theorem array_keeps_undefined (xs : List Value) :
    text (.arr (.undef::xs)) = text (.arr (.null::xs)) := by simp [text,elements]

/-- For a plain body the observer returns undefined at every visit. Only
    the root's own stream property selects the response parser. -/
def observe (root : Bool) (key : String) (v : Value) (current : Bool) :=
  if piRootStream root key then v.scalarEq (.bool true) else current

def parser (v : Value) := observe true "stream" (v.get "stream") false

theorem nested_keeps_parser (key : String) (v : Value) (current : Bool) :
    observe false key v current = current := by simp [observe,piRootStream]

theorem parser_reads_only_root (v : Value) : parser v = (v.get "stream").scalarEq (.bool true) := by
  simp [parser,observe,piRootStream]

def visible (v : Value) := ((text v).toUTF8,parser v)

theorem wire_distinguishes_iff (ops : PublicOps) (r : Request) (a b : Value) (same : publicAgreement a b) :
    visible (sourceRecord ops r a) ≠ visible (sourceRecord ops r b) ↔
      credentialClass r a ≠ credentialClass r b ∧ visible (record ops r a false) ≠ visible (record ops r a true) :=
  source_observation_iff visible ops r a b same

def publicBytes (h : Hop) := (h.target,h.verb,h.body.map String.toUTF8)

theorem request_bytes (ops : PublicOps) (r : Request) (opts : Value)
    (provider : r.model.get "provider" = .str stock.provider) (base : r.model.get "baseUrl" = .str stock.base)
    (c : Call) (locked : Option Stored) (key : String) (resolved : access false c locked = some key)
    (selected : opts.get "apiKey" = .str key) (budget : Nat) (errors : List Failure) (p : Packet)
    (sent : p ∈ attempts stock (fun s => text (record ops r opts s)) false c locked budget errors) :
    p.body.toUTF8 = (text (sourceRecord ops r opts)).toUTF8 :=
  congrArg String.toUTF8 (delivered_body ops r opts text provider base c locked key resolved selected budget errors p sent)

theorem transmitted_json (ops : PublicOps) (r : Request) (opts : Value)
    (provider : r.model.get "provider" = .str stock.provider) (base : r.model.get "baseUrl" = .str stock.base)
    (c : Call) (locked : Option Stored) (key : String) (resolved : access false c locked = some key)
    (selected : opts.get "apiKey" = .str key) (budget : Nat) (errors : List Failure) (p : Packet)
    (sent : p ∈ attempts stock (fun s => text (record ops r opts s)) false c locked budget errors) :
    stringify (sourceRecord ops r opts) = some p.body := by
  obtain ⟨fields,shape,_⟩ := source_record_encoded ops r opts
  rw [delivered_body ops r opts text provider base c locked key resolved selected budget errors p sent,shape]
  rfl

theorem retry_bytes_private (x y : PublicOps) (r : Request) (opts opts' : Value) (prompt : x.prompt = y.prompt)
    (otherFields : ∀ k ∈ responseBodyReads.toList, k ≠ "env" → k ≠ "cacheRetention" → opts.get k = opts'.get k)
    (retention : effective x.ambient opts = effective y.ambient opts')
    (a b : Call) (la lb : Option Stored) (ka kb : String)
    (ga : access false a la = some ka) (gb : access false b lb = some kb)
    (pa pb : Packet) (sa : packet stock (fun s => text (record x r opts s)) ka = some pa)
    (sb : packet stock (fun s => text (record y r opts' s)) kb = some pb)
    (same : ka.startsWith "sk-" = kb.startsWith "sk-") (budget : Nat) (errors : List Failure)
    (rs : List PiRedirect.Reply) :
    let view := fun p => (hops (start stock p) piRedirectLimit.toNat rs).map publicBytes
    (attempts stock (fun s => text (record x r opts s)) false a la budget errors).map view =
      (attempts stock (fun s => text (record y r opts' s)) false b lb budget errors).map view := by
  have h := environment_through_retries x y r text opts opts' prompt otherFields retention a b la lb ka kb
    ga gb pa pb sa sb same budget errors rs
  have norm (hop : Hop) : publicBytes (eraseAuth hop) = publicBytes hop := rfl
  simpa only [List.map_map,Function.comp_def,norm] using congrArg (List.map (List.map publicBytes)) h

end HarnessSecurity.PiJSONWire
