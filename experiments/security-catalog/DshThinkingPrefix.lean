import ImageRequest
import «DshPrefixProgram.types»

namespace HarnessSecurity.DshThinkingPrefix
open PiBody

/- JS code units use RestoreHeader's injective embedding. Key ordering and
    finite number rendering use the same implementations as the HTTP wire model. -/
mutual
  def jsText : Value → String
    | .str s => ImageRequest.quoted s
    | .obj fs => "{" ++ String.intercalate "," ((PiJSONWire.sortedFields (jsMembers fs)).map
        (fun (k,v) => ImageRequest.quoted k ++ ":" ++ v)) ++ "}"
    | .arr xs => "[" ++ String.intercalate "," (jsItems xs) ++ "]"
    | .num n => PiJSONNumber.number n
    | .bool b => if b then "true" else "false"
    | .null | .undef => "null"
  termination_by v => sizeOf v
  def jsMembers : List (String × Value) → List (String × String)
    | [] => []
    | (k,v)::fs => match v with
      | .undef => jsMembers fs
      | x => (k,jsText x)::jsMembers fs
  termination_by fs => sizeOf fs
  def jsItems : List Value → List String
    | [] => []
    | x::xs => jsText x :: jsItems xs
  termination_by xs => sizeOf xs
end

def stringVal : Value → String | .str s => s | _ => ""
def items : Value → List Value | .arr xs => xs | _ => []
def role (m : Value) := stringVal (m.get "role")
def blocks (m : Value) := items (m.get "content")
def signed (b : Value) := Pure.dpbSigned (stringVal (b.get "type"))
  ((b.get "redacted").scalarEq (.bool true)) (!(stringVal (b.get "thinkingSignature")).isEmpty)
def strip (m : Value) := m.put "content" (.arr ((blocks m).filter (fun b => !signed b)))

structure Row where
  identity : Nat
  message : Value

/-- IDs denote JS object identity, including aliases. A structurally equal
    assistant constructed separately may have a different Map entry. -/
abbrev Recorded := Nat → Option String
abbrev Hash := String → String
def hashInput (previous : String) (v : Value) := previous ++ String.singleton (Char.ofNat 0) ++ jsText v
def initial (ctx : Value) := Value.obj [
  ("systemPrompt",(ctx.get "systemPrompt").coalesce .null), ("tools",(ctx.get "tools").coalesce .null)]

def scanRound (seen : Bool) : List Row → Option Nat
  | [] => none
  | r::rs =>
    if role r.message == "assistant" then (if seen then some rs.length else none)
    else if role r.message == "toolResult" then scanRound true rs else none

def kept (manual : Bool) (ms : List Row) := if manual then scanRound false ms.reverse else none

def remove (lookup : Recorded) (keep : Option Nat) (index : Nat) (previous : String) (r : Row) :=
  Pure.dpbRemove (role r.message) (stringVal (r.message.get "api")) (keep == some index)
    (lookup r.identity == some previous) ((blocks r.message).any signed)

structure Step where
  index : Nat
  previous : String
  changed : Bool
  sent : Value

def step (lookup : Recorded) (keep : Option Nat) (i : Nat) (prev : String) (r : Row) : Step :=
  let changed := remove lookup keep i prev r
  ⟨i, prev, changed, if changed then strip r.message else r.message⟩

structure Trace where
  steps : List Step
  finalDigest : String

def walk (hash : Hash) (lookup : Recorded) (keep : Option Nat) (i : Nat) (prev : String) : List Row → Trace
  | [] => ⟨[], prev⟩
  | r::rs =>
    let s := step lookup keep i prev r
    let rest := walk hash lookup keep (i+1) (hash (hashInput prev s.sent)) rs
    ⟨s::rest.steps,rest.finalDigest⟩

structure Result where
  sent : List Value
  digest : Option String
  changedAt : List Nat
  notices : List Nat
  hashInputs : List String

def bindPrefix (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool) (ctx : Value) (ms : List Row) : Result :=
  if !Pure.dpbBound api then ⟨ms.map Row.message,none,[],[],[]⟩ else
    let first := hashInput Pure.dpbSeed (initial ctx)
    let t := walk hash lookup (kept manual ms) 0 (hash first) ms
    let changed := (t.steps.filter Step.changed).map Step.index
    ⟨t.steps.map Step.sent,some t.finalDigest,changed,if changed.isEmpty then [] else [changed.length],
      first :: t.steps.map (fun s => hashInput s.previous s.sent)⟩

theorem final_hash_sent (hash : Hash) (lookup : Recorded) (keep : Option Nat) (i : Nat) (prev : String) (ms : List Row) :
    (walk hash lookup keep i prev ms).finalDigest =
      (walk hash lookup keep i prev ms).steps.foldl (fun d s => hash (hashInput d s.sent)) prev := by
  induction ms generalizing i prev with
  | nil => rfl
  | cons r rs ih => exact ih (i+1) _

theorem step_after_prefix (hash : Hash) (lookup : Recorded) (keep : Option Nat) (i : Nat)
    (prev : String) (pre : List Row) (r : Row) (post : List Row) :
    (walk hash lookup keep i prev (pre ++ r::post)).steps[pre.length]? =
      some (step lookup keep (i+pre.length) (walk hash lookup keep i prev pre).finalDigest r) := by
  induction pre generalizing i prev with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.cons_append,List.length_cons,walk,List.getElem?_cons_succ,Nat.add_right_comm,
      Nat.add_assoc,Nat.add_comm 1] using ih (i+1) (hash (hashInput prev (step lookup keep i prev x).sent))

private theorem get_set_content (fs : List (String × Value)) (v : Value) :
    (Value.obj (Value.setField "content" v fs)).get "content" = v := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1 = "content"
    · simp [Value.setField,h,Value.get]
    · simpa [Value.setField,h,Value.get] using ih

theorem stripped_content (m : Value) : blocks (strip m) = (blocks m).filter (fun b => !signed b) := by
  cases m <;> try rfl
  rename_i fs
  simp only [blocks,strip,Value.put,get_set_content,items]

theorem stripped_other_fields (fs : List (String × Value)) (k : String) (other : "content" ≠ k) :
    (strip (.obj fs)).get k = (Value.obj fs).get k :=
  Value.get_put_other _ _ _ _ other ⟨_,rfl⟩

theorem survival_iff (lookup : Recorded) (keep : Option Nat) (i : Nat) (prev : String) (r : Row)
    (assistant : role r.message = "assistant") (anthropic : stringVal (r.message.get "api") = "anthropic-messages")
    (b : Value) (mem : b ∈ blocks r.message) (sig : signed b = true) :
    b ∈ blocks (step lookup keep i prev r).sent ↔ keep = some i ∨ lookup r.identity = some prev := by
  have anySigned := List.any_eq_true.mpr ⟨b,mem,sig⟩
  by_cases k : keep = some i <;> by_cases d : lookup r.identity = some prev <;>
    simp [step,remove,Pure.dpbRemove,assistant,anthropic,k,d,anySigned,mem,stripped_content,sig]

private theorem tool_suffix (back : List Row) (tools : ∀ r ∈ back, role r.message = "toolResult")
    (rest : List Row) (seen : Bool) :
    scanRound seen (back ++ rest) = scanRound (seen || !back.isEmpty) rest := by
  induction back generalizing seen with
  | nil => simp
  | cons r rs ih =>
    simp only [List.cons_append,scanRound,tools r (by simp)]
    simpa using ih (fun x hx => tools x (List.mem_cons_of_mem _ hx)) true

theorem open_round_exception (pre : List Row) (r : Row) (suffix : List Row)
    (asst : role r.message = "assistant") (one : suffix ≠ [])
    (tools : ∀ x ∈ suffix, role x.message = "toolResult") :
    kept true (pre ++ r::suffix) = some pre.length := by
  simp only [kept,ite_true,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [tool_suffix suffix.reverse (fun x hx => tools x (List.mem_reverse.mp hx))]
  simp [scanRound,asst,one]

private theorem scan_shape (back : List Row) (seen : Bool) (i : Nat)
    (hit : scanRound seen back = some i) :
    ∃ newer r older, back = newer ++ r::older ∧ older.length = i ∧ role r.message = "assistant" ∧
      (∀ x ∈ newer, role x.message = "toolResult") ∧ (seen = true ∨ newer ≠ []) := by
  induction back generalizing seen with
  | nil => simp [scanRound] at hit
  | cons r rs ih =>
    by_cases a : role r.message = "assistant"
    · cases seen with
      | false => simp [scanRound,a] at hit
      | true =>
        exact ⟨[],r,rs,rfl,by simpa [scanRound,a] using hit,a,by simp,Or.inl rfl⟩
    · by_cases t : role r.message = "toolResult"
      · have next : scanRound true rs = some i := by simpa [scanRound,a,t] using hit
        obtain ⟨newer,x,older,eq,len,assistant,tools,_⟩ := ih true next
        refine ⟨r::newer,x,older,by simp [eq],len,assistant,?_,by simp⟩
        intro y mem
        rcases List.mem_cons.mp mem with same|tail
        · simpa [same] using t
        · exact tools y tail
      · simp [scanRound,a,t] at hit

theorem exception_only (manual : Bool) (ms : List Row) (i : Nat) (hit : kept manual ms = some i) :
    manual = true ∧ ∃ pre r post, ms = pre ++ r::post ∧ pre.length = i ∧
      role r.message = "assistant" ∧ post ≠ [] ∧ ∀ x ∈ post, role x.message = "toolResult" := by
  cases manual with
  | false => simp [kept] at hit
  | true =>
    obtain ⟨newer,r,older,eq,len,a,tools,nonempty⟩ := scan_shape ms.reverse false i hit
    refine ⟨rfl,older.reverse,r,newer.reverse,?_,by simpa using len,a,?_,?_⟩
    · simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse eq
    · simpa using nonempty
    · exact fun x hx => tools x (List.mem_reverse.mp hx)

/-- At this exact history position, compare against the digest of the messages
    actually kept or filtered before it. The exception is computed over the full history. -/
theorem bound_history_survival (hash : Hash) (lookup : Recorded) (ctx : Value)
    (capable enabled off adaptive : Bool) (pre : List Row) (r : Row) (post : List Row)
    (assistant : role r.message = "assistant") (anthropic : stringVal (r.message.get "api") = "anthropic-messages")
    (b : Value) (mem : b ∈ blocks r.message) (sig : signed b = true) :
    let manual := Pure.dpbManual capable enabled off adaptive
    let all := pre ++ r::post
    let keep := kept manual all
    let d := (walk hash lookup keep 0 (hash (hashInput Pure.dpbSeed (initial ctx))) pre).finalDigest
    ∃ sent, (bindPrefix hash lookup "anthropic-messages" manual ctx all).sent[pre.length]? = some sent ∧
      (b ∈ blocks sent ↔ keep = some pre.length ∨ lookup r.identity = some d) := by
  dsimp only
  let keep := kept (Pure.dpbManual capable enabled off adaptive) (pre ++ r::post)
  let first := hash (hashInput Pure.dpbSeed (initial ctx))
  let prev := (walk hash lookup keep 0 first pre).finalDigest
  refine ⟨(step lookup keep pre.length prev r).sent,?_,survival_iff _ _ _ _ _ assistant anthropic _ mem sig⟩
  have atPos := step_after_prefix hash lookup keep 0 first pre r post
  simp only [Nat.zero_add] at atPos
  change ((walk hash lookup keep 0 first (pre ++ r::post)).steps.map Step.sent)[pre.length]? = _
  rw [List.getElem?_map,atPos]
  rfl

theorem other_protocol (hash : Hash) (lookup : Recorded) (api : String) (unbound : api ≠ "anthropic-messages")
    (manual : Bool) (ctx : Value) (ms : List Row) :
    bindPrefix hash lookup api manual ctx ms = ⟨ms.map Row.message,none,[],[],[]⟩ := by
  simp [bindPrefix,Pure.dpbBound,unbound]

/-- Once both versions of a message are filtered, changing only discarded
    blocks cannot change the following digest chain or any later binding decision.
    The keep index and starting digest are those of the common prefix. -/
theorem stale_payload_private (hash : Hash) (lookup : Recorded) (keep : Option Nat)
    (i : Nat) (prev : String) (a b : Row) (tail : List Row)
    (left : remove lookup keep i prev a = true) (right : remove lookup keep i prev b = true)
    (publicFields : strip a.message = strip b.message) :
    walk hash lookup keep i prev (a::tail) = walk hash lookup keep i prev (b::tail) := by
  have eqStep : step lookup keep i prev a = step lookup keep i prev b := by
    simp [step,left,right,publicFields]
  simp only [walk,eqStep]

theorem notice_count (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool) (ctx : Value) (ms : List Row) :
    let out := bindPrefix hash lookup api manual ctx ms
    out.notices = (if out.changedAt.isEmpty then [] else [out.changedAt.length]) := by
  unfold bindPrefix
  split <;> rfl

end HarnessSecurity.DshThinkingPrefix
