import SpillStorage

namespace HarnessSecurity.SpillPreview
open SpillStorage Lean Pure

/-- Under DSH's monotone text tariff, binary-search fitText returns the
    longest scalar-aligned end whose UTF-16 length fits this allocation. -/
private def prefixUnits : List Char → Nat → List Char
  | [],_ => []
  | c::cs,n => if width c ≤ n then c :: prefixUnits cs (n - width c) else []

private def prefixBlocks : List String → Nat → List String × List String
  | [],_ => ([],[])
  | s :: ss, budget =>
    if price s ≤ budget then
      let (front,rest) := prefixBlocks ss (budget - price s)
      (s :: front,rest)
    else
      let chars := s.toList
      let kept := prefixUnits chars ((budget - spOverhead.toNat) * spDensity.toNat)
      (if kept.isEmpty then [] else [String.ofList kept],String.ofList (chars.drop kept.length) :: ss)

private def reverseBlocks (xs : List String) := xs.reverse.map fun s => String.ofList s.toList.reverse

private def flatten (xs : List String) : List Char := xs.flatMap String.toList

private theorem take_units_exact (xs : List Char) (n : Nat) :
    prefixUnits xs n ++ xs.drop (prefixUnits xs n).length = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : width c ≤ n
    · simp [prefixUnits,h,ih]
    · simp [prefixUnits,h]

private theorem prefix_exact (xs : List String) (budget : Nat) :
    flatten (prefixBlocks xs budget).1 ++ flatten (prefixBlocks xs budget).2 = flatten xs := by
  induction xs generalizing budget with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : price s ≤ budget
    · simpa [prefixBlocks,h,flatten,List.append_assoc] using
        congrArg (s.toList ++ ·) (ih (budget-price s))
    · simp only [prefixBlocks,h,↓reduceIte]
      generalize hn : (prefixUnits s.toList ((budget-spOverhead.toNat)*spDensity.toNat)) = kept
      have hk := take_units_exact s.toList ((budget-spOverhead.toNat)*spDensity.toNat)
      rw [hn] at hk
      cases kept with
      | nil => simp [flatten]
      | cons c cs =>
        simpa [flatten,List.append_assoc] using congrArg (· ++ flatten ss) hk

private theorem reverse_flatten (xs : List String) :
    flatten (reverseBlocks xs) = (flatten xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [flatten,reverseBlocks] using congrArg (· ++ x.toList.reverse) ih

structure Ends where
  head : List String
  middle : List String
  tail : List String

def splitContent (budget : Nat) (texts : List String) : Ends :=
  let (head,rest) := prefixBlocks texts ((budget+1)/2)
  let (tail,mid) := prefixBlocks (reverseBlocks rest) (budget/2)
  ⟨head,reverseBlocks mid,reverseBlocks tail⟩

/-- At every budget the two retained ends and the omitted middle partition
    the original Unicode scalar sequence, with no reordering or overlap. -/
theorem split_partitions_text (budget : Nat) (texts : List String) :
    let e := splitContent budget texts
    e.head.flatMap String.toList ++ e.middle.flatMap String.toList ++ e.tail.flatMap String.toList =
      texts.flatMap String.toList := by
  have front := prefix_exact texts ((budget+1)/2)
  generalize hp : prefixBlocks texts ((budget+1)/2) = pair at *
  rcases pair with ⟨head,rest⟩
  have back := prefix_exact (reverseBlocks rest) (budget/2)
  generalize ht : prefixBlocks (reverseBlocks rest) (budget/2) = pair at *
  rcases pair with ⟨tail,mid⟩
  have restored := congrArg List.reverse back
  simp only [reverse_flatten,List.reverse_append,List.reverse_reverse] at restored
  simp only [splitContent,hp,ht]
  change flatten head ++ flatten (reverseBlocks mid) ++ flatten (reverseBlocks tail) = flatten texts
  rw [reverse_flatten,reverse_flatten,List.append_assoc,restored]
  exact front

def bytes (texts : List String) := (texts.map String.utf8ByteSize).sum
def retain (cap : Nat) (texts : List String) (ref : Saved) : Option (List String) :=
  let notice := fun n : Nat => spNotice (toString n) ref.locator ref.hint
  let worst := notice (bytes texts)
  if price worst > cap then none else
    let budget := cap - (price spGap + price ("\n\n" ++ worst))
    let cut := splitContent budget texts
    let head := cut.head
    let tail := cut.tail
    let footer := notice (bytes texts - bytes head - bytes tail)
    some [if head.isEmpty && tail.isEmpty then footer else String.join head ++ spGap ++ String.join tail ++ "\n\n" ++ footer]

structure Completion where
  /-- A successfully returned locator, even if the subsequent preview failed. -/
  saved : Option Saved
  retained : Option (List String)
  warning : Option String
  deriving BEq

private def warn (msg : String) := some ("spill-policy: " ++ msg ++ "; keeping the inline content")
structure Trace where
  attempt : Option Request
  events : List Event
  done_ : Option Completion
  deriving BEq

def observe (i : Input) (root : String) (sha : String → String) (nonce : String)
    (steps : List Attempt) (writeError closeError : Option String) : Trace :=
  let label := match i.origin with | .log => "dispatch" | .post .. => "result"
  match request i with
  | none =>
    let warning := if SpillStorage.eligible i && !spInline ((display i).map price).sum i.cap then
      if i.owner.isNone then warn ("Error: no session owner for " ++ i.tool ++ " " ++ label)
      else warn "Error: no ctx.spillStore backend loaded"
      else none
    ⟨none,[],some ⟨none,none,warning⟩⟩
  | some r =>
    let io := writePlan root sha nonce r writeError closeError steps
    let completed := io.result.map fun
      | .error msg => ⟨none,none,warn msg⟩
      | .ok ref =>
        let preview := retain i.cap (display i) ref
        ⟨some ref,preview,if preview.isNone then warn ("Error: spill notice for " ++ i.tool ++ " exceeds maxInlineTokens") else none⟩
    ⟨some r,io.events,completed⟩

theorem save_precedes_preview (i : Input) (root : String) (sha : String → String) (nonce : String)
    (steps : List Attempt) (w c : Option String) (r : Request) (ref : Saved)
    (requested : request i = some r) (saved : (writePlan root sha nonce r w c steps).result = some (.ok ref)) :
    ((observe i root sha nonce steps w c).done_.bind Completion.saved) = some ref := by
  simp [observe,requested,saved]

theorem failed_write_has_no_preview (i : Input) (root : String) (sha : String → String) (nonce : String)
    (steps : List Attempt) (w c : Option String) (r : Request) (msg : String)
    (requested : request i = some r) (failed : (writePlan root sha nonce r w c steps).result = some (.error msg)) :
    (observe i root sha nonce steps w c).done_ = some ⟨none,none,warn msg⟩ := by simp [observe,requested,failed]

theorem replaced_body_private (i : Input) (x y chosen : List String) (k : String) (v n : Bool)
    (root : String) (sha : String → String) (nonce : String) (steps : List Attempt) (w c : Option String) :
    observe {i with origin := .post k v n,body := x,replacement := some chosen} root sha nonce steps w c =
    observe {i with origin := .post k v n,body := y,replacement := some chosen} root sha nonce steps w c := rfl

/-- At the stock top-level web_search post hook, the downstream accept
    decision retained the registry content (no value or content override).
    The registered search tool and classified errors render text blocks. -/
def searchTrace (session id root : String) (sha : String → String) (nonce : String) (steps : List Attempt)
    (we ce : Option String) (v : SearchBatch.View) := v.returned.map fun j =>
  let content := (ToolCompletion.decode j).content.map fun b => ToolCompletion.textOf ((ToolCompletion.fld b "text").getD .null)
  observe ⟨.post "accept" false false,"web_search",id,some session,true,spDefaultLimit.toNat,content,none⟩ root sha nonce steps we ce

/-- Stock search has no tool-owned finalizer. For a live caller reaching the
    post hook, a spill can replace content but keeps the machine-readable value. -/
def settle (r : ToolCompletion.Record) (done_ : Completion) :=
  let change := match done_.retained with
    | none => ToolCompletion.Replacement.keep
    | some texts => .content (some (texts.map ToolCompletion.textBlock))
  let env : ToolCompletion.Environment :=
    ⟨fun _ => .ok none,fun _ => .ok (.accept change []),fun _ => .error ⟨"unreachable",none⟩,fun _ => .ok none⟩
  ToolCompletion.complete env true false true r

theorem retained_keeps_value_and_meta (r : ToolCompletion.Record) (done_ : Completion) :
    (settle r done_).status = r.status ∧ (settle r done_).metadata = r.metadata := by
  cases r with | mk st _ _ _ => cases st <;> cases done_ with | mk _ retained _ => cases retained <;> exact ⟨rfl,rfl⟩

def published (session id root : String) (sha : String → String) (nonce : String) (steps : List Attempt)
    (we ce : Option String) (v : SearchBatch.View) := do
  let j ← v.returned
  let trace ← searchTrace session id root sha nonce steps we ce v
  let output := trace.done_.map fun d => ToolCompletion.pack (settle (ToolCompletion.decode j) d)
  return (trace,output)

theorem search_key_substitution (queries : List String) (ql cap : Nat) (o : WebEgress.MessageOptions)
    (left right : String → Authorization.Issued) (t : String → SearchBatch.Timing) (quote host : String → String)
    (wire₁ wire₂ : String → WebEgress.Http → SearchResult.Wire) (s : SearchBatch.Schedule)
    (session id root : String) (sha : String → String) (nonce : String) (steps : List Attempt) (we ce : Option String)
    (same : ∀ qs, SearchBatch.parse queries ql = .ok qs → ∀ q ∈ qs,
      (left q).target.kind = (right q).target.kind ∧
      (WebEgress.messageOut o q (.grant (left q)) (t q).early (t q).recording true (t q).late).sent.map (wire₁ q) =
      (WebEgress.messageOut o q (.grant (right q)) (t q).early (t q).recording true (t q).late).sent.map (wire₂ q)) :
    published session id root sha nonce steps we ce
      (SearchBatch.dispatch queries ql cap host (fun q => SearchBatch.child o q (left q) (t q) cap quote host (wire₁ q)) s) =
    published session id root sha nonce steps we ce
      (SearchBatch.dispatch queries ql cap host (fun q => SearchBatch.child o q (right q) (t q) cap quote host (wire₂ q)) s) := by
  rw [SearchBatch.batch_key_substitution queries ql cap o left right t quote host wire₁ wire₂ s same]

end HarnessSecurity.SpillPreview
