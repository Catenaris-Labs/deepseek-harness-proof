import DshWriterSource
import «DshWriterProgram.types»

namespace HarnessSecurity.DshReplayWriter
open PiBody DshThinkingPrefix DshReplayEnvelope DshWriterSource

def requestedModel (msg : Value) (requested : Option String) : Value :=
  (requested.map Value.str).getD (msg.get "model")

def envelope (h : Value) (marks : List Value) : Value :=
  .obj [("response",h),("blocks",.arr marks)]

def marks (msg : Value) := (blocks msg).map annotation

def keep (kind : String) (block : Value) := Pure.drwKeep kind (stringVal (block.get "type"))

/-- The assembler's output positions are positions in the ordered list of first-seen
    blocks, independently of their numeric stream indices. -/
def selected (kind : String) (body : List Value) := body.filter (keep kind)

def paired (kind : String) (body metadata : List Value) :=
  (body.zip metadata).filter (fun p => keep kind p.1)

def written (kind : String) (body : List Value) (msg : Value) (requested : Option String)
    (digest : Option String) (hasReplay : Bool) : Value :=
  if hasReplay && body.length == (marks msg).length then
    envelope (header msg (requestedModel msg requested) digest) ((paired kind body (marks msg)).map Prod.snd)
  else .undef

/-- For a pi-ai stream reaching its first terminal event, with its done/error tag
    and the latched tool-argument error. EOF carries no envelope. -/
def carries (done badArgs : Bool) (msg : Value) :=
  done && !Pure.drwReject badArgs (stringVal (msg.get "stopReason"))

theorem pair_positions (kind : String) (body metadata : List Value) (lengths : body.length = metadata.length) :
    (paired kind body metadata).map Prod.fst = selected kind body := by
  induction body generalizing metadata with
  | nil => cases metadata <;> simp_all [paired,selected]
  | cons b bs ih =>
    cases metadata with
    | nil => simp at lengths
    | cons m ms =>
      have tail := ih ms (by simpa using lengths)
      cases h : keep kind b <;> simp_all [paired,selected]

theorem pair_alignment (kind : String) (body metadata : List Value) (alignedBefore : aligned body metadata = true) :
    aligned (selected kind body) ((paired kind body metadata).map Prod.snd) = true := by
  induction body generalizing metadata with
  | nil => cases metadata <;> simp_all [aligned,paired,selected]
  | cons b bs ih =>
    cases metadata with
    | nil => simp [aligned] at alignedBefore
    | cons m ms =>
      have parts := Bool.and_eq_true_iff.mp alignedBefore
      have tail := ih ms parts.2
      cases h : keep kind b <;> simp_all [selected,paired,aligned]

private theorem envelope_header (h : Value) (ms : List Value) :
    (envelope h ms).get "response" = h := rfl

private theorem envelope_marks (h : Value) (ms : List Value) :
    (envelope h ms).get "blocks" = .arr ms := rfl

private theorem shape_envelope (js : Value → String) (h : Value) (ms : List Value) :
    shape js (envelope h ms) = (shape js (envelope h []) && ms.all (blockOK js)) := by
  have obj (xs : List Value) : objectOK (envelope h xs) = true := rfl
  simp [shape,envelope_header,envelope_marks,obj,isArr,items]

private theorem retained_valid (js : Value → String) (kind : String) (bs ms : List Value)
    (valid : ms.all (blockOK js) = true) :
    ((paired kind bs ms).map Prod.snd).all (blockOK js) = true := by
  induction bs generalizing ms with
  | nil => simp [paired]
  | cons b bs ih =>
    cases ms with
    | nil => simp [paired]
    | cons m ms =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp valid
      have tail := ih ms rest
      cases h : keep kind b <;> simp_all [paired]

/-- A writer envelope that the stock importer could read before pruning remains
    admissible after the assembler drops tool calls and their aligned annotations. -/
theorem pruning_preserves_admission (js : Value → String) (src h : Value) (kind : String)
    (body metadata : List Value) (admitted : ready js src body (envelope h metadata) = true) :
    ready js src (selected kind body) (envelope h ((paired kind body metadata).map Prod.snd)) = true := by
  simp only [ready,envelope_header,envelope_marks,items,shape_envelope js h metadata,
    Bool.and_eq_true_iff] at admitted
  obtain ⟨⟨⟨headOK,valid⟩,source⟩,positions⟩ := admitted
  unfold ready
  rw [shape_envelope, envelope_header, envelope_marks]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨headOK,retained_valid js kind body metadata valid⟩,source⟩,
    pair_alignment kind body metadata positions⟩

private theorem find_optional (m : Value) (k : String) (ne : k ≠ "prefixDigest") :
    (DshReplaySource.optional m k).find? (fun p => p.1 == "prefixDigest") = none := by
  unfold DshReplaySource.optional
  cases m.get k <;> simp [ne]

theorem header_digest (msg requested : Value) (digest : Option String) :
    strOpt ((header msg requested digest).get "prefixDigest") = digest := by
  cases digest <;> simp [header,Value.get,List.find?_append,find_optional,digestFields,strOpt]

theorem written_digest (kind : String) (body : List Value) (msg : Value) (requested : Option String)
    (digest : Option String) (hasReplay : Bool) :
    strOpt (((written kind body msg requested digest hasReplay).get "response").get "prefixDigest") =
      (if hasReplay && body.length == (marks msg).length then digest else none) := by
  unfold written
  split
  · exact header_digest _ _ _
  · rfl

/-- The digest of exactly the ordered messages handed to the SDK, starting with
    the public system/tool prefix. No hash injectivity assumption is needed. -/
def digestOfSent (hash : Hash) (ctx : Value) (sent : List Value) :=
  sent.foldl (fun d m => hash (hashInput d m)) (hash (hashInput Pure.dpbSeed (initial ctx)))

theorem sent_digest (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool)
    (ctx : Value) (rows : List Row) :
    let req := bindPrefix hash lookup api manual ctx rows
    req.digest = (if Pure.dpbBound api then some (digestOfSent hash ctx req.sent) else none) := by
  dsimp only
  cases bound : Pure.dpbBound api <;> simp [bindPrefix,bound,digestOfSent,final_hash_sent,List.foldl_map]

/-- Exact round trip from the SDK request, through the response's finish chunk and
    assembler, to digest registration on a fresh assistant reconstructed from that event.
    readBody is the committed content (which can differ on interruption).
    The stock reader supplies its format, attribution, and alignment decision. -/
theorem recovered_request_digest_iff (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool)
    (ctx : Value) (rows : List Row) (msg : Value) (requested : Option String)
    (done badArgs : Bool) (kind : String) (assembled readBody : List Value)
    (jsString : Value → String) (parse : String → Value) (src : Value)
    (old : Recorded) (id : Nat) (fresh : old id = none) (d : String) :
    let req := bindPrefix hash lookup api manual ctx rows
    let raw := written kind assembled msg requested req.digest (carries done badArgs msg)
    record old id (run jsString parse src readBody raw).digest id = some d ↔
      ready jsString src readBody raw = true ∧
      carries done badArgs msg = true ∧ assembled.length = (marks msg).length ∧
      Pure.dpbBound api = true ∧ digestOfSent hash ctx req.sent = d := by
  dsimp only
  rw [fresh_registration _ _ _ _ _ _ _ fresh, written_digest, sent_digest]
  cases c : carries done badArgs msg <;> by_cases l : assembled.length = (marks msg).length <;>
    cases b : Pure.dpbBound api <;> simp [l]

inductive Exit where | complete | interrupted | failed
  deriving BEq

/-- A successful synchronous session append. An interrupted attempt can commit
    only its visible text/reasoning prefix, while referencing the same assembler. -/
def committedBody (exit : Exit) (kind : String) (duplicate : Bool)
    (complete interrupted : List Value) : Option (List Value) :=
  match exit with
  | .complete => if kind == "error" || kind == "aborted" || duplicate then none else some complete
  | .interrupted => if interrupted.isEmpty then none else some interrupted
  | .failed => none

def journal (exit : Exit) (kind : String) (duplicate : Bool) (assembled interrupted : List Value)
    (msg : Value) (requested : Option String) (digest : Option String) (done badArgs : Bool) :=
  (committedBody exit kind duplicate (selected kind assembled) interrupted).map
    (fun body => (body, written kind assembled msg requested digest (carries done badArgs msg)))

theorem journal_registration_iff (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool)
    (ctx : Value) (rows : List Row) (msg : Value) (requested : Option String)
    (done badArgs : Bool) (kind : String) (assembled interrupted : List Value) (exit : Exit)
    (duplicate : Bool) (jsString : Value → String) (parse : String → Value) (src : Value)
    (old : Recorded) (id : Nat) (fresh : old id = none) (d : String) :
    let req := bindPrefix hash lookup api manual ctx rows
    let raw := written kind assembled msg requested req.digest (carries done badArgs msg)
    let event := journal exit kind duplicate assembled interrupted msg requested req.digest done badArgs
    (event.bind (fun (body,metaValue) => record old id (run jsString parse src body metaValue).digest id)) = some d ↔
      ∃ body, committedBody exit kind duplicate (selected kind assembled) interrupted = some body ∧
        ready jsString src body raw = true ∧
        carries done badArgs msg = true ∧ assembled.length = (marks msg).length ∧
        Pure.dpbBound api = true ∧ digestOfSent hash ctx req.sent = d := by
  dsimp only
  cases e : committedBody exit kind duplicate (selected kind assembled) interrupted with
  | none => simp [journal,e]
  | some body =>
    simpa [journal,e] using recovered_request_digest_iff hash lookup api manual ctx rows msg requested
      done badArgs kind assembled body jsString parse src old id fresh d

/-- A signed block already present in the imported Anthropic assistant on the next
    request survives exactly at the manual exception or when the two requests'
    actual prefix digests agree and the writer and reader both admitted the data. -/
theorem roundtrip_signature_iff (hash : Hash) (firstLookup : Recorded) (firstApi : String)
    (firstManual : Bool) (firstCtx : Value) (firstRows : List Row) (reply : Value)
    (requested : Option String) (done badArgs : Bool) (kind : String) (assembled interrupted : List Value)
    (exit : Exit) (duplicate : Bool) (body : List Value)
    (committed : committedBody exit kind duplicate (selected kind assembled) interrupted = some body)
    (jsString : Value → String) (parse : String → Value) (src : Value)
    (old : Recorded) (id : Nat) (fresh : old id = none)
    (later : List (Nat × Option String)) (distinct : ∀ p ∈ later, p.1 ≠ id)
    (nextCtx : Value) (capable enabled off adaptive : Bool) (pre post : List Row) (msg block : Value)
    (assistant : role msg = "assistant") (protocol : stringVal (msg.get "api") = "anthropic-messages")
    (mem : block ∈ blocks msg) (sig : signed block = true) :
    let first := bindPrefix hash firstLookup firstApi firstManual firstCtx firstRows
    let raw := written kind assembled reply requested first.digest (carries done badArgs reply)
    let imported := run jsString parse src body raw
    let lookup := install (record old id imported.digest) later
    let manual := Pure.dpbManual capable enabled off adaptive
    let rows := pre ++ ⟨id,msg⟩::post
    let keepIndex := kept manual rows
    let nextPrefix := (walk hash lookup keepIndex 0 (hash (hashInput Pure.dpbSeed (initial nextCtx))) pre).finalDigest
    imported.message = some msg →
      ∃ sent, journal exit kind duplicate assembled interrupted reply requested first.digest done badArgs = some (body,raw) ∧
        (bindPrefix hash lookup "anthropic-messages" manual nextCtx rows).sent[pre.length]? = some sent ∧
        (block ∈ blocks sent ↔ keepIndex = some pre.length ∨ ready jsString src body raw = true ∧
          carries done badArgs reply = true ∧ assembled.length = (marks reply).length ∧
          Pure.dpbBound firstApi = true ∧ digestOfSent hash firstCtx first.sent = nextPrefix) := by
  dsimp only
  intro made
  obtain ⟨sent,_,pos,condition⟩ := restored_signature_iff jsString parse src body _ id msg made old fresh
    later distinct hash nextCtx capable enabled off adaptive pre post assistant protocol block mem sig
  refine ⟨sent,by simp [journal,committed],pos,condition.trans (or_congr_right ?_)⟩
  apply and_congr_right
  intro _
  rw [written_digest,sent_digest]
  cases c : carries done badArgs reply <;> by_cases l : assembled.length = (marks reply).length <;>
    cases b : Pure.dpbBound firstApi <;> simp [l]

end HarnessSecurity.DshReplayWriter
