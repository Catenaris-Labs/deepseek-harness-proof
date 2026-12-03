import SearchBatch
import «ToolCompletionProgram.types»

namespace HarnessSecurity.ToolCompletion
open Lean Pure

abbrev Blocks := List Json
def fld (j : Json) (name : String) := (j.getObjVal? name).toOption
def textOf (j : Json) := j.getStr?.toOption.getD ""
def elems (j : Json) := (j.getArr?.toOption.getD #[]).toList

structure Fault where
  message : String
  info : Option Json := none
  deriving BEq

inductive Status
  | success (value : Json) (concludes : Bool)
  | failure (err : Json)
  deriving BEq

/-- The fields materializeFinalResult admits from a lossless JSON result. -/
structure Record where
  status : Status
  content : Blocks
  metadata : Option Json := none
  contexts : Option (List Json) := none
  deriving BEq

def decode (j : Json) : Record :=
  let status := if fld j "isError" == some (toJson true) then .failure ((fld j "error").getD .null)
    else .success ((fld j "value").getD .null) (fld j "concludesTurn" == some (toJson true))
  ⟨status,elems ((fld j "content").getD .null),fld j "meta",(fld j "additionalContexts").map elems⟩

private def opt (name : String) (v : Option Json) := v.toList.map fun j => (name,j)

def pack (r : Record) := Json.mkObj <|
  [("content",toJson r.content)] ++ opt "meta" r.metadata ++ opt "additionalContexts" (r.contexts.map toJson) ++
  match r.status with
  | .success v concludes => [("isError",toJson false),("value",v)] ++
      (if concludes then [("concludesTurn",toJson true)] else [])
  | .failure e => [("isError",toJson true),("error",e)]

def textBlock (s : String) := Json.mkObj [("type",toJson "text"),("text",toJson s)]
def errData (e : Fault) := Json.mkObj ([("message",toJson e.message)] ++ opt "info" e.info)
def thrown (e : Fault) : Record := ⟨.failure (errData e),[textBlock (srErrorContent e.message)],none,none⟩
def isFailure (r : Record) := match r.status with | .failure _ => true | _ => false
def present (xs : List Json) := if xs.isEmpty then none else some xs

def feedbackMessage (blocks : Blocks) :=
  let msg := String.intercalate "\n" (blocks.map fun b =>
    let kind := textOf ((fld b "type").getD .null)
    if kind = "text" then textOf ((fld b "text").getD .null) else tcNonText kind)
  if msg.isEmpty then tcEmptyFeedback else msg

def blocked (blocks : Blocks) (info : Option Json) (contexts : List Json) : Record :=
  ⟨.failure (errData ⟨feedbackMessage blocks,info⟩),blocks,none,present contexts⟩

/-- Own-property presence matters even when the value is undefined. -/
inductive Replacement | keep | content (v : Option Blocks) | value (v : Option Json) | both
inductive Decision
  | block (feedback : Blocks) (info : Option Json) (contexts : List Json)
  | accept (change : Replacement) (contexts : List Json)

structure Projection where
  content : Blocks
  metadata : Option Json
  concludes : Bool

abbrev Renderer := Option Json → Except Fault Projection
abbrev Transform := Record → Except Fault (Option Blocks)

private def route (failed : Bool) : Decision → String
  | .block .. => tcRoute "block" false false failed
  | .accept ch _ =>
    let hc := match ch with | .both | .content _ => true | _ => false
    let hv := match ch with | .both | .value _ => true | _ => false
    tcRoute "accept" hc hv failed

def post (r : Record) (d : Decision) (render : Renderer) : Except Fault Record := do
  let action := route (isFailure r) d
  match d with
  | .block blocks info cs => return blocked blocks info cs
  | .accept change cs =>
    if action = "both" then throw ⟨tcBothError,none⟩
    if action = "failed" then throw ⟨tcFailedError,none⟩
    let allContexts := r.contexts.getD [] ++ cs
    if action = "value" then
      let v := match change with | .value x => x | _ => none
      let p ← render v
      return ⟨.success (v.getD .null) p.concludes,p.content,p.metadata,present allContexts⟩
    let content := match change with | .content new => new.getD r.content | _ => r.content
    return {r with content, contexts := (present allContexts).orElse (fun _ => r.contexts)}

def transform (f : Transform) (r : Record) : Except Fault Record := do
  let v ← f r
  return {r with content := v.getD r.content}

def cancelled (bodyInvoked : Bool) (r : Record) : Record :=
  {decode (SearchBatch.abortEnvelope (!bodyInvoked)) with contexts := present (r.contexts.getD [])}

structure Environment where
  project : Transform
  decide : Record → Except Fault Decision
  render : Renderer
  finalize : Transform

def recover : Except Fault Record → Record | .error e => thrown e | .ok r => r

def complete (env : Environment) (postResult callerCancelled bodyInvoked : Bool) (r : Record) :=
  let selected := if !postResult then r else recover (do
    let p ← transform env.project r
    let d ← env.decide p
    let after ← post p d env.render
    return if tcCancel callerCancelled (isFailure after) then cancelled bodyInvoked after else after)
  recover (transform env.finalize selected)

inductive Reaction | ok | throws (message : String) | rejects (message : String)
structure Published where
  event : String
  returned : Json
  /-- Callback order is registration order. Warnings are indexed by callback,
      independently of the ordering of asynchronous promise rejections. -/
  delivered : List Json
  warnings : List (Option String)
  deriving BEq

def publish (tool callId : String) (observers : List (Json → Reaction)) (r : Record) : Published :=
  let j := pack r
  ⟨tcEvent,j,observers.map (fun _ => j),observers.map fun f => match f j with
    | .ok => none | .throws e | .rejects e => some (tcWarning tool callId e)⟩

theorem block_drops_prior (x y : Record) (feedback : Blocks) (info : Option Json)
    (contexts : List Json) (left right : Renderer) :
    post x (.block feedback info contexts) left = post y (.block feedback info contexts) right := rfl

theorem block_exact (r : Record) (feedback : Blocks) (info : Option Json)
    (contexts : List Json) (render : Renderer) :
    post r (.block feedback info contexts) render =
      .ok ⟨.failure (errData ⟨feedbackMessage feedback,info⟩),feedback,none,present contexts⟩ := rfl

theorem replace_failed_value_rejected (e : Json) (bs : Blocks) (m : Option Json) (cs : Option (List Json))
    (v : Option Json) (added : List Json) (render : Renderer) :
    post ⟨.failure e,bs,m,cs⟩ (.accept (.value v) added) render = .error ⟨tcFailedError,none⟩ := rfl

theorem replacement_revalidates (v : Json) (old : Json) (flag : Bool) (bs : Blocks)
    (m : Option Json) (cs : Option (List Json)) (added : List Json) (render : Renderer) (p : Projection)
    (ok : render (some v) = .ok p) :
    post ⟨.success old flag,bs,m,cs⟩ (.accept (.value (some v)) added) render =
      .ok ⟨.success v p.concludes,p.content,p.metadata,present (cs.getD [] ++ added)⟩ := by
  have hroute : route false (.accept (.value (some v)) added) = "value" := rfl
  simp [post,isFailure,hroute,ok,bind,Except.bind,pure,Except.pure]

theorem content_preserves_status (r : Record) (v : Option Blocks) (cs : List Json) (render : Renderer) :
    (post r (.accept (.content v) cs) render).toOption.map Record.status = some r.status := by
  cases r with | mk st _ _ _ => cases st <;> rfl

theorem content_preserves_metadata (r : Record) (v : Option Blocks) (cs : List Json) (render : Renderer) :
    (post r (.accept (.content v) cs) render).toOption.map Record.metadata = some r.metadata := by
  cases r with | mk st _ _ _ => cases st <;> rfl

/-- If both projected candidates receive the same block decision, the whole
    remaining pipeline, including the finalizer, is insensitive to both old
    values, both prior errors, and the two lists of deferred contexts. -/
theorem block_completion_independent (env : Environment) (a b pa pb : Record)
    (ha : transform env.project a = .ok pa) (hb : transform env.project b = .ok pb)
    (feedback : Blocks) (info : Option Json) (cs : List Json)
    (da : env.decide pa = .ok (.block feedback info cs)) (db : env.decide pb = .ok (.block feedback info cs))
    (ca cb ia ib : Bool) :
    complete env true ca ia a = complete env true cb ib b := by
  simp [complete,ha,hb,da,db,block_exact,tcCancel,isFailure,bind,Except.bind,pure,Except.pure]

theorem block_stays_error (env : Environment) (r p : Record) (projected : transform env.project r = .ok p)
    (fb : Blocks) (info : Option Json) (cs : List Json) (decided : env.decide p = .ok (.block fb info cs))
    (cancel invoked : Bool) :
    isFailure (complete env true cancel invoked r) = true ∧
    (complete env true cancel invoked r).metadata = none := by
  have selected : complete env true cancel invoked r = recover (transform env.finalize (blocked fb info cs)) := by
    simp [complete,projected,decided,block_exact,tcCancel,isFailure,blocked,recover,bind,Except.bind,pure,Except.pure]
  rw [selected]
  unfold transform
  cases env.finalize (blocked fb info cs) <;> exact ⟨rfl,rfl⟩

theorem transform_preserves_identity (f : Transform) (r out : Record) (h : transform f r = .ok out) :
    out.status = r.status ∧ out.metadata = r.metadata ∧ out.contexts = r.contexts := by
  cases h' : f r <;> simp [transform,h',bind,Except.bind,pure,Except.pure] at h
  subst out
  simp

theorem final_result_skips_policy (a b : Environment) (same : a.finalize = b.finalize)
    (c i : Bool) (r : Record) : complete a false c i r = complete b false c i r := by
  simp [complete,same]

theorem cancellation_drops_value (invoked : Bool) (r : Record) :
    (cancelled invoked r).status = (decode (SearchBatch.abortEnvelope (!invoked))).status ∧
    (cancelled invoked r).contexts = present (r.contexts.getD []) := by simp [cancelled]

theorem observers_receive_returned (tool id : String) (obs : List (Json → Reaction)) (r : Record) :
    ∀ j ∈ (publish tool id obs r).delivered, j = (publish tool id obs r).returned := by simp [publish]

theorem observer_failure_cannot_replace_result (tool id : String) (a b : List (Json → Reaction)) (r : Record) :
    (publish tool id a r).returned = (publish tool id b r).returned := rfl

def searchPublication (env : Environment) (postResult cancel invoked : Bool) (id : String)
    (obs : List (Json → Reaction)) (v : SearchBatch.View) :=
  v.returned.map fun j => publish "web_search" id obs (complete env postResult cancel invoked (decode j))

/-- Post-execute hooks have access to their ambient environment. This corollary
    holds for the same public hook behavior, including errors and diagnostics. -/
theorem search_key_substitution (queries : List String) (ql cap : Nat) (o : WebEgress.MessageOptions)
    (left right : String → Authorization.Issued) (t : String → SearchBatch.Timing) (quote host : String → String)
    (wire₁ wire₂ : String → WebEgress.Http → SearchResult.Wire) (s : SearchBatch.Schedule)
    (env : Environment) (postResult cancel invoked : Bool) (id : String) (obs : List (Json → Reaction))
    (same : ∀ qs, SearchBatch.parse queries ql = .ok qs → ∀ q ∈ qs,
      (left q).target.kind = (right q).target.kind ∧
      (WebEgress.messageOut o q (.grant (left q)) (t q).early (t q).recording true (t q).late).sent.map (wire₁ q) =
      (WebEgress.messageOut o q (.grant (right q)) (t q).early (t q).recording true (t q).late).sent.map (wire₂ q)) :
    searchPublication env postResult cancel invoked id obs
      (SearchBatch.dispatch queries ql cap host (fun q => SearchBatch.child o q (left q) (t q) cap quote host (wire₁ q)) s) =
    searchPublication env postResult cancel invoked id obs
      (SearchBatch.dispatch queries ql cap host (fun q => SearchBatch.child o q (right q) (t q) cap quote host (wire₂ q)) s) := by
  rw [SearchBatch.batch_key_substitution queries ql cap o left right t quote host wire₁ wire₂ s same]

end HarnessSecurity.ToolCompletion
