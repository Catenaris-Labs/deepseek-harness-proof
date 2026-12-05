import DshReplaySource
import «DshReplayProgram.types»

namespace HarnessSecurity.DshReplayEnvelope
open PiBody DshThinkingPrefix DshReplaySource

def isObj : Value → Bool | .obj _ => true | _ => false
def isArr : Value → Bool | .arr _ => true | _ => false
def isNull : Value → Bool | .null => true | _ => false
def isStr : Value → Bool | .str _ => true | _ => false
def isBool : Value → Bool | .bool _ => true | _ => false
def defined : Value → Bool | .undef => false | _ => true
def objectOK (v : Value) := !Pure.dreBadObject (isObj v || isNull v || isArr v) (isNull v) (isArr v)
def fieldOK (test : Value → Bool) (v : Value) (k : String) :=
  !Pure.dreBadOptional (defined (v.get k)) (test (v.get k))
def blockOK (jsString : Value → String) (v : Value) :=
  objectOK v && tags.contains (jsString (v.get "type")) &&
  blockStrings.all (fieldOK isStr v) && fieldOK isBool v "redacted"

/-- jsString denotes normal completion of the two JavaScript String conversions.
    The source retains the original values after these membership tests. -/
def shape (jsString : Value → String) (raw : Value) :=
  let h := raw.get "response"
  let bs := raw.get "blocks"
  objectOK raw && objectOK h && !Pure.dreWrongTag (stringVal (h.get "kind")) &&
  (h.get "version").scalarEq (.num Pure.dreVersion) &&
  required.all (fun k => !Pure.dreBadRequired (isStr (h.get k)) (stringVal (h.get k)).isEmpty) &&
  stops.contains (jsString (h.get "stopReason")) && responseStrings.all (fieldOK isStr h) &&
  isArr bs && (items bs).all (blockOK jsString)

def sourceOK (source header : Value) :=
  !Pure.dreWrongProvider (stringVal (header.get "provider")) (stringVal (source.get "provider")) &&
  !Pure.dreWrongModel (stringVal (header.get "model")) (stringVal (source.get "model"))

def pairOK (body annotation : Value) :=
  (annotation.get "type").scalarEq (body.get "type") && tags.contains (stringVal (body.get "type"))

def aligned : List Value → List Value → Bool
  | [], [] => true
  | b::bs, m::ms => pairOK b m && aligned bs ms
  | _, _ => false

def joinBlocks (parse : String → Value) : List Value → List Value → Option (List Value)
  | [], [] => some []
  | b::bs, m::ms => do
    guard (pairOK b m)
    let x ← combine parse b m
    return x :: (← joinBlocks parse bs ms)
  | _, _ => none

private theorem combine_some (parse : String → Value) (b m : Value) (ok : pairOK b m = true) :
    (combine parse b m).isSome = true := by
  have t := (Bool.and_eq_true_iff.mp ok).2
  simp [tags] at t
  rcases t with t|t|t <;> simp [combine,t]

theorem join_iff (parse : String → Value) (bs ms : List Value) :
    (joinBlocks parse bs ms).isSome = aligned bs ms := by
  induction bs generalizing ms with
  | nil => cases ms <;> rfl
  | cons b bs ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      cases h : pairOK b m with
      | false => simp [joinBlocks,aligned,h]
      | true =>
        have someBlock := combine_some parse b m h
        cases p : combine parse b m <;> simp [p] at someBlock
        rename_i x
        have tail := ih ms
        cases q : joinBlocks parse bs ms <;> simp_all [joinBlocks,aligned,guard]

theorem join_position (parse : String → Value) (bs ms out : List Value)
    (ok : joinBlocks parse bs ms = some out) :
    bs.length = ms.length ∧ out.length = bs.length ∧
      ∀ (i : Nat) (b m : Value), bs[i]? = some b → ms[i]? = some m → out[i]? = combine parse b m := by
  induction bs generalizing ms out with
  | nil =>
    cases ms <;> simp_all [joinBlocks]
  | cons b bs ih =>
    cases ms with
    | nil => simp [joinBlocks] at ok
    | cons m ms =>
      simp only [joinBlocks,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,x,projected,tail,joined,eq⟩ := ok
      cases Option.some.inj eq
      obtain ⟨sizes,outSize,atIndex⟩ := ih _ _ joined
      refine ⟨by simp [sizes],by simp [outSize],?_⟩
      intro i y z hy hz
      cases i with
      | zero => simp_all
      | succ i => exact atIndex i y z hy hz

private def payloadKey (k : String) := ["type","text","thinking","id","name","arguments"].contains k

/-- Observe the reconstructed public content independently of the replay-only annotations. -/
def payload : Value → Value
  | .obj fs => .obj (fs.filter fun p => payloadKey p.1)
  | v => v

private theorem optional_filtered (m : Value) (k : String) (notPayload : payloadKey k = false) :
    ((DshReplaySource.optional m k).filter fun p => payloadKey p.1) = [] := by
  unfold DshReplaySource.optional
  cases m.get k <;> simp [notPayload]

theorem block_payload_independent (parse : String → Value) (b m n : Value) :
    (combine parse b m).map payload = (combine parse b n).map payload := by
  unfold combine
  split <;> simp only [Option.map_some, payload, List.filter_append, List.filter_cons,
    optional_filtered _ _ (by decide : payloadKey "textSignature" = false),
    optional_filtered _ _ (by decide : payloadKey "thoughtSignature" = false),
    optional_filtered _ _ (by decide : payloadKey "thinkingSignature" = false),
    optional_filtered _ _ (by decide : payloadKey "namespace" = false),
    optional_filtered _ _ (by decide : payloadKey "redacted" = false)]

theorem native_payload_independent (parse : String → Value) (bs a b left right : List Value)
    (ha : joinBlocks parse bs a = some left) (hb : joinBlocks parse bs b = some right) :
    left.map payload = right.map payload := by
  induction bs generalizing a b left right with
  | nil => cases a <;> cases b <;> simp_all [joinBlocks]
  | cons x xs ih =>
    cases a with
    | nil => simp [joinBlocks] at ha
    | cons y ys =>
      cases b with
      | nil => simp [joinBlocks] at hb
      | cons z zs =>
        simp only [joinBlocks,bind,Option.bind_eq_some_iff] at ha hb
        obtain ⟨_,_,u,hu,us,hus,eq⟩ := ha
        obtain ⟨_,_,v,hv,vs,hvs,eq'⟩ := hb
        cases Option.some.inj eq
        cases Option.some.inj eq'
        have one := block_payload_independent parse x y z
        simpa [hu,hv,ih ys zs us vs hus hvs] using one

def usage : Value := .obj [("input",.num 0),("output",.num 0),("cacheRead",.num 0),("cacheWrite",.num 0),
  ("totalTokens",.num 0),("cost",.obj [("input",.num 0),("output",.num 0),("cacheRead",.num 0),
    ("cacheWrite",.num 0),("total",.num 0)])]

def nativeMessage (h : Value) (xs : List Value) : Value := .obj
  ([("role",.str "assistant"),("content",.arr xs),("api",h.get "api"),("provider",h.get "provider"),("model",h.get "model")] ++
    optional h "responseModel" ++ optional h "responseId" ++ optional h "providerThinkingLevel" ++
    [("usage",usage),("stopReason",h.get "stopReason"),("timestamp",.num 0)])

def neutralBlocks (parse : String → Value) : List Value → Option (List Value)
  | [] => some []
  | b::bs => do
    if stringVal (b.get "type") == "image" then none else
      let part := combine parse b (.obj [])
      return part.toList ++ (← neutralBlocks parse bs)

def neutralMessage (src : Value) (xs : List Value) : Value := .obj [("role",.str "assistant"),("content",.arr xs),
  ("api",.str "dsh-foreign"),("provider",src.get "provider"),("model",src.get "model"),("usage",usage),
  ("stopReason",.str (if xs.any (fun x => stringVal (x.get "type") == "toolCall") then "toolUse" else "stop")),("timestamp",.num 0)]

def strOpt : Value → Option String | .str s => some s | _ => none

structure Native where
  message : Value
  digest : Option String

def attempt (jsString : Value → String) (parse : String → Value) (src : Value) (bs : List Value) (raw : Value) :
    Option Native := do
  let h := raw.get "response"
  guard (shape jsString raw && sourceOK src h)
  let xs ← joinBlocks parse bs (items (raw.get "blocks"))
  return ⟨nativeMessage h xs,strOpt (h.get "prefixDigest")⟩

def ready (jsString : Value → String) (src : Value) (bs : List Value) (raw : Value) :=
  shape jsString raw && sourceOK src (raw.get "response") && aligned bs (items (raw.get "blocks"))

theorem native_iff (jsString : Value → String) (parse : String → Value) (src : Value) (bs : List Value) (raw : Value) :
    (attempt jsString parse src bs raw).isSome = ready jsString src bs raw := by
  unfold attempt ready
  cases h : shape jsString raw && sourceOK src (raw.get "response") with
  | false => simp [guard,h]
  | true =>
    have j := join_iff parse bs (items (raw.get "blocks"))
    cases e : joinBlocks parse bs (items (raw.get "blocks")) <;> simp_all [guard]

structure Outcome where
  message : Option Value
  diagnostic : Bool
  digest : Option String

def run (jsString : Value → String) (parse : String → Value) (src : Value) (bs : List Value) (raw : Value) : Outcome :=
  match attempt jsString parse src bs raw with
  | some n => ⟨some n.message,false,n.digest⟩
  | none => ⟨(neutralBlocks parse bs).map (neutralMessage src),defined raw,none⟩

theorem failed_state_erased (jsString : Value → String) (parse : String → Value) (src : Value)
    (bs : List Value) (a b : Value) (badA : ready jsString src bs a = false)
    (badB : ready jsString src bs b = false) :
    (run jsString parse src bs a).message = (run jsString parse src bs b).message ∧
    (run jsString parse src bs a).digest = none := by
  have no (x : Value) (h : ready jsString src bs x = false) : attempt jsString parse src bs x = none := by
    have p := native_iff jsString parse src bs x
    cases e : attempt jsString parse src bs x <;> simp_all
  simp [run,no a badA,no b badB]

theorem digest_iff (jsString : Value → String) (parse : String → Value) (src : Value) (bs : List Value)
    (raw : Value) (d : String) :
    (run jsString parse src bs raw).digest = some d ↔
      ready jsString src bs raw = true ∧ strOpt ((raw.get "response").get "prefixDigest") = some d := by
  have status := native_iff jsString parse src bs raw
  cases e : attempt jsString parse src bs raw with
  | none => simp_all [run]
  | some n =>
    have accepted := e
    unfold attempt at accepted
    simp only [bind,Option.bind_eq_some_iff] at accepted
    obtain ⟨_,_,xs,_,eq⟩ := accepted
    cases Option.some.inj eq
    simp_all [run]

/-- A fresh SDK assistant is the key in the per-conversion JS Map. -/
def record (old : Recorded) (identity : Nat) (digest : Option String) : Recorded :=
  fun key => if key == identity then digest.orElse (fun _ => old key) else old key

theorem fresh_registration (jsString : Value → String) (parse : String → Value) (src : Value)
    (bs : List Value) (raw : Value) (old : Recorded) (id : Nat) (fresh : old id = none) (d : String) :
    record old id (run jsString parse src bs raw).digest id = some d ↔
      ready jsString src bs raw = true ∧ strOpt ((raw.get "response").get "prefixDigest") = some d := by
  simpa [record,fresh] using digest_iff jsString parse src bs raw d

theorem other_identity (old : Recorded) (id key : Nat) (d : Option String) (other : key ≠ id) :
    record old id d key = old key := by simp [record,other]

def install (old : Recorded) : List (Nat × Option String) → Recorded
  | [] => old
  | (id,d)::tail => install (record old id d) tail

theorem later_objects_preserve (old : Recorded) (entries : List (Nat × Option String)) (id : Nat)
    (distinct : ∀ p ∈ entries, p.1 ≠ id) : install old entries id = old id := by
  induction entries generalizing old with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨k,d⟩ := p
    change install (record old k d) tail id = old id
    rw [ih _ (fun x hx => distinct x (List.mem_cons_of_mem _ hx))]
    exact other_identity old k id d (Ne.symm (distinct (k,d) (by simp)))

/-- Compose registration on the freshly reconstructed assistant with the binder on
    the actual sent prefix. A digest on a different object cannot supply this match. -/
theorem restored_signature_iff (jsString : Value → String) (parse : String → Value)
    (src : Value) (bs : List Value) (raw : Value) (id : Nat) (msg : Value)
    (made : (run jsString parse src bs raw).message = some msg) (old : Recorded) (fresh : old id = none)
    (later : List (Nat × Option String)) (distinct : ∀ p ∈ later, p.1 ≠ id)
    (hash : Hash) (ctx : Value) (capable enabled off adaptive : Bool) (pre post : List Row)
    (assistant : role msg = "assistant") (protocol : stringVal (msg.get "api") = "anthropic-messages")
    (block : Value) (mem : block ∈ blocks msg) (sig : signed block = true) :
    let out := run jsString parse src bs raw
    let lookup := install (record old id out.digest) later
    let manual := Pure.dpbManual capable enabled off adaptive
    let rows := pre ++ ⟨id,msg⟩::post
    let keep := kept manual rows
    let d := (walk hash lookup keep 0 (hash (hashInput Pure.dpbSeed (initial ctx))) pre).finalDigest
    ∃ sent, out.message = some msg ∧ (bindPrefix hash lookup "anthropic-messages" manual ctx rows).sent[pre.length]? = some sent ∧
      (block ∈ blocks sent ↔ keep = some pre.length ∨
        ready jsString src bs raw = true ∧ strOpt ((raw.get "response").get "prefixDigest") = some d) := by
  dsimp only
  let r : Row := ⟨id,msg⟩
  let lookup := install (record old id (run jsString parse src bs raw).digest) later
  obtain ⟨sent,atPos,iff⟩ := bound_history_survival hash lookup ctx capable enabled off adaptive pre r post
    assistant protocol block mem sig
  refine ⟨sent,made,atPos,iff.trans (or_congr_right ?_)⟩
  change install (record old id _) later id = some _ ↔ _
  rw [later_objects_preserve _ later id distinct]
  exact fresh_registration jsString parse src bs raw old id fresh _

end HarnessSecurity.DshReplayEnvelope
