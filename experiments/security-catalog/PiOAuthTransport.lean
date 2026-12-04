import PiOAuth
import PiRedirect
import «PiFormProgram.types»

namespace HarnessSecurity.PiOAuthTransport
open PiOAuth PiRedirect

/-- Node receives Web IDL scalar strings. URLSearchParams encodes their UTF-8
    bytes, with space encoded separately from a literal plus. -/
private def hex (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 65 + n - 10)

private def encodeByte (v : UInt8) : String :=
  let n := v.toNat
  if (n : Int) = Pure.piFormSpace then "+"
  else if Pure.piFormPlain n then String.singleton (Char.ofNat n)
  else String.ofList ['%',hex (n / 16),hex (n % 16)]

def component (s : String) : String := String.join (s.toUTF8.data.toList.map encodeByte)

private def pairs : List String → List String
  | k :: v :: tail => (component k ++ "=" ++ component v) :: pairs tail
  | _ => []

def encodedForm (req : Outbound) : String := String.intercalate "&" (pairs req.form.toList)

def endpoint : Target := ⟨⟨"https:","auth.openai.com",""⟩,"/api/accounts/oauth/token"⟩

def first (req : Outbound) : Hop := ⟨endpoint,req.verb,none,some (encodedForm req)⟩

def formSends (trace : List Hop) : List (Target × String) :=
  trace.filterMap (fun h => h.body.map (fun body => (h.target,body)))

/-- Destinations reached while the initial POST form is still in the request.
    Input locations are the Fetch resolver's admitted HTTP(S) targets. -/
def destinations (here : Target) : Nat → List PiRedirect.Reply → List Target
  | n + 1, r :: rest =>
    here :: (if Pure.piRedirectStatus r.status && !Pure.piRedirectGet r.status "POST"
      then r.nextTarget.toList.flatMap (fun dst => destinations dst n rest) else [])
  | _, _ => [here]

theorem erased_form (s : Hop) (n : Nat) (rs : List PiRedirect.Reply) (gone : s.body = none) :
    formSends (hops s n rs) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro item h
  obtain ⟨q,member,found⟩ := List.mem_filterMap.mp h
  simp [rewritten_body_stays_absent s rs n gone q member] at found

theorem post_form_destinations (s : Hop) (body : String) (n : Nat) (rs : List PiRedirect.Reply)
    (post : s.verb = "POST") (hasForm : s.body = some body) :
    formSends (hops s n rs) = (destinations s.target n rs).map (fun dst => (dst,body)) := by
  induction n generalizing s rs with
  | zero => simp [hops,destinations,formSends,hasForm]
  | succ n ih =>
    cases rs with
    | nil => simp [hops,destinations,formSends,hasForm]
    | cons r rest =>
      rcases r with ⟨status, target⟩
      cases target with
      | none =>
        by_cases red : Pure.piRedirectStatus status <;>
          simp [hops,follow,destinations,formSends,red,hasForm]
      | some dst =>
        by_cases red : Pure.piRedirectStatus status
        · by_cases change : Pure.piRedirectGet status "POST"
          · let q : Hop := ⟨dst,"GET",if s.target.origin = dst.origin then s.auth else none,none⟩
            have step : follow s ⟨status,some dst⟩ = some q := by simp [follow,red,post,change,q]
            have tail := erased_form q n rest rfl
            simpa [hops,step,destinations,red,change,formSends,hasForm] using
              congrArg (List.cons (s.target,body)) tail
          · let q : Hop := ⟨dst,"POST",if s.target.origin = dst.origin then s.auth else none,some body⟩
            have step : follow s ⟨status,some dst⟩ = some q := by simp [follow,red,post,change,hasForm,q]
            have tail := ih q rest rfl rfl
            simpa [hops,step,destinations,red,change,formSends,hasForm,q] using
              congrArg (List.cons (s.target,body)) tail
        · simp [hops,follow,destinations,formSends,red,hasForm]

def issued (req : Outbound) : Prop :=
  (∃ id code verifier, req = exchange id code verifier) ∨ (∃ s, refresh s = some req)

theorem issued_request (req : Outbound) (sent : issued req) :
    req.endpoint = endpoint.origin.protocol ++ "//" ++ endpoint.origin.hostname ++ endpoint.pathQuery ∧
    req.verb = "POST" ∧ req.redirect = none := by
  rcases sent with ⟨id,code,verifier,rfl⟩ | ⟨s,ok⟩
  · exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,rfl⟩ := (refresh_sent_iff ..).mp ok
    exact ⟨rfl,rfl,rfl⟩

theorem issued_form_trace (req : Outbound) (sent : issued req) (rs : List PiRedirect.Reply) :
    formSends (hops (first req) Pure.piRedirectLimit.toNat rs) =
      (destinations endpoint Pure.piRedirectLimit.toNat rs).map (fun dst => (dst,encodedForm req)) :=
  post_form_destinations _ _ _ _ (issued_request req sent).2.1 rfl

/-- A policy can constrain both origin and path. This criterion uses only
    public redirect metadata, independent of the code, verifier or refresh token. -/
theorem authorized_recipients_iff (allow : Target → Prop) (req : Outbound)
    (sent : issued req) (rs : List PiRedirect.Reply) :
    (∀ d b, (d,b) ∈ formSends (hops (first req) Pure.piRedirectLimit.toNat rs) → allow d) ↔
      (∀ d ∈ destinations endpoint Pure.piRedirectLimit.toNat rs, allow d) := by
  rw [issued_form_trace req sent rs]
  simp

def hideForm (s : Hop) : Hop := {s with body := none}

theorem follow_hide (s : Hop) (r : PiRedirect.Reply) :
    (follow s r).map hideForm = follow (hideForm s) r := by
  rcases r with ⟨status,target⟩
  cases target with
  | none => simp [follow]
  | some dst =>
    by_cases ok : Pure.piRedirectStatus status
    · cases change : Pure.piRedirectGet status s.verb <;> (simp [follow,hideForm,ok,change]; rfl)
    · simp [follow,ok]

theorem hide_trace (s : Hop) (n : Nat) (rs : List PiRedirect.Reply) :
    (hops s n rs).map hideForm = hops (hideForm s) n rs := by
  induction n generalizing s rs with
  | zero => simp [hops]
  | succ n ih =>
    cases rs with
    | nil => simp [hops]
    | cons r rest =>
      have same := follow_hide s r
      cases step : follow s r with
      | none => simp [step] at same; simp [hops,step,← same]
      | some q => simp [step] at same; simp [hops,step,← same,ih]

/-- Suppress the payload only at recipients authorized to obtain it. Retain
    full modeled request data everywhere else. -/
def observe (allow : Target → Bool) (s : Hop) : Hop := if allow s.target then hideForm s else s

theorem authorized_view (allow : Target → Bool) (req : Outbound) (sent : issued req)
    (rs : List PiRedirect.Reply) (bound : ∀ d ∈ destinations endpoint Pure.piRedirectLimit.toNat rs, allow d = true) :
    (hops (first req) Pure.piRedirectLimit.toNat rs).map (observe allow) =
      hops (hideForm (first req)) Pure.piRedirectLimit.toNat rs := by
  rw [← hide_trace]
  apply List.map_congr_left
  intro h member
  cases ok : allow h.target with
  | true => simp [observe,ok]
  | false =>
    cases present : h.body with
    | none => simp [observe,ok,hideForm,← present]
    | some b =>
      have saw : (h.target,b) ∈ formSends (hops (first req) Pure.piRedirectLimit.toNat rs) :=
        List.mem_filterMap.mpr ⟨h,member,by simp [present]⟩
      have yes := (authorized_recipients_iff (fun d => allow d = true) req sent rs).mpr bound _ _ saw
      simp [ok] at yes

theorem credential_substitution (allow : Target → Bool) (a b : Outbound)
    (sa : issued a) (sb : issued b) (rs : List PiRedirect.Reply)
    (bound : ∀ d ∈ destinations endpoint Pure.piRedirectLimit.toNat rs, allow d = true) :
    (hops (first a) Pure.piRedirectLimit.toNat rs).map (observe allow) =
      (hops (first b) Pure.piRedirectLimit.toNat rs).map (observe allow) := by
  rw [authorized_view allow a sa rs bound, authorized_view allow b sb rs bound]
  simp [hideForm,first,(issued_request a sa).2.1,(issued_request b sb).2.1]

end HarnessSecurity.PiOAuthTransport
