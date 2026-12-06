import GrantYamlDocument
import Authorization

namespace HarnessSecurity.GrantLogout
open Pure GrantYaml GrantYamlDocument

/-- The other successful cold parse in the stock layout is a versioned file
    containing just the device. Malformed text and a valid signed-out file
    have distinct results. -/
def deviceFile (device : String) := beforeDevice ++ device ++ "\n"

def coldRead (text : String) : Option (String × Option String) :=
  if let some (id, grant) := readDocument defaultTag text then some (id, some grant)
  else (readDeviceOnly text).map fun id => (id, none)

theorem cold_with_grant (d t : String) (hd : '\n' ∉ d.toList) (ht : SignInExchange.tokenOK t = true) :
    coldRead (document defaultTag d t) = some (d, some t) := by
  simp [coldRead, document_roundtrip _ _ _ hd ht]

/-- Split off the one device line using the same scanner as the account-file
    recognizer. The remaining body is empty after deleting the account entry. -/
theorem cold_device_only (d : String) (hd : '\n' ∉ d.toList) :
    coldRead (deviceFile d) = some (d, none) := by
  obtain ⟨device, empty⟩ := device_only_parse d hd
  simp [coldRead, deviceFile, device, empty]

structure Removal where
  file : String
  returned : Bool
  deriving Repr

/-- Locked reconciliation has its own snapshot. A missing key takes the
    source's no-write path, which still awaits lock release. For a present
    key, publication and acknowledgement come from the actual mutation model. -/
def removeLocal (text : String) (parent target : String) (ready renderOK afterOK unlockOK : Bool)
    (host : SecretFile.Host) : Removal := Id.run do
  if !ready then return ⟨text, false⟩
  let some (device, grant) := coldRead text | return ⟨text, false⟩
  if grant.isNone then return ⟨text, unlockOK⟩
  let next := deviceFile device
  let ctx : SecretFile.Context := ⟨ready, if renderOK then some next else none, afterOK, unlockOK⟩
  let m := SecretFile.mutation (.erase true) parent target ctx host
  return ⟨if m.notice.isSome then next else text, m.acknowledgedWrite⟩

theorem removal_outcome (d t parent target : String) (ready renderOK afterOK unlockOK : Bool)
    (host : SecretFile.Host) (hd : '\n' ∉ d.toList) (ht : SignInExchange.tokenOK t = true) :
    let text := document defaultTag d t
    let pub := ready && renderOK && decide ((SecretFile.replace .erase parent target (deviceFile d) host).finish = .published)
    removeLocal text parent target ready renderOK afterOK unlockOK host =
      ⟨if pub then deviceFile d else text, pub && afterOK && unlockOK⟩ := by
  cases ready <;> cases renderOK <;>
    cases h : (SecretFile.replace .erase parent target (deviceFile d) host).finish <;>
    simp [removeLocal, cold_with_grant _ _ hd ht, SecretFile.mutation, SecretFile.Edit.site,
      SecretFile.Edit.changes, sfSkipDelete, h]

theorem absent_removal (d parent target : String) (ready renderOK afterOK unlockOK : Bool)
    (host : SecretFile.Host) (hd : '\n' ∉ d.toList) :
    removeLocal (deviceFile d) parent target ready renderOK afterOK unlockOK host =
      ⟨deviceFile d, ready && unlockOK⟩ := by
  cases ready <;> simp [removeLocal, cold_device_only _ hd]

/-- The account captures the credential before entering the local writer.
    The second document is what reconciliation actually found under the lock. -/
def signOut (captured locked parent target : String) (ready renderOK afterOK unlockOK live : Bool)
    (host : SecretFile.Host) (schedule : List AccountRoute.Attempt) : String × List AccountRoute.Request :=
  match coldRead captured with
  | some (_, some token) =>
    let rem := removeLocal locked parent target ready renderOK afterOK unlockOK host
    (rem.file, if rem.returned && live then AccountRoute.revocations ⟨AccountRoute.platform,token⟩
       (acLimit.toNat + 1) schedule else [])
  | _ => (locked, [])

theorem signed_out_stays_local (d locked parent target : String) (ready renderOK afterOK unlockOK live : Bool)
    (host : SecretFile.Host) (schedule : List AccountRoute.Attempt) (hd : '\n' ∉ d.toList) :
    signOut (deviceFile d) locked parent target ready renderOK afterOK unlockOK live host schedule = (locked, []) := by
  simp [signOut, cold_device_only _ hd]

theorem revocation_origin (a b old current parent target : String) (ready renderOK afterOK unlockOK live : Bool)
    (host : SecretFile.Host) (schedule : List AccountRoute.Attempt)
    (ha : '\n' ∉ a.toList) (hb : '\n' ∉ b.toList)
    (hx : SignInExchange.tokenOK old = true) (hy : SignInExchange.tokenOK current = true) :
    let out := signOut (document defaultTag a old) (document defaultTag b current) parent target
      ready renderOK afterOK unlockOK live host schedule
    out.2.length ≤ 6 ∧ ∀ req ∈ out.2,
      coldRead out.1 = some (b, none) ∧
      (SecretFile.replace .erase parent target (deviceFile b) host).finish = .published ∧
      (afterOK && unlockOK && live) = true ∧ req = AccountRoute.build .logout {} old := by
  intro out
  have proj := removal_outcome b current parent target ready renderOK afterOK unlockOK host hb hy
  dsimp only [out,signOut]
  rw [cold_with_grant _ _ ha hx]
  simp only [proj]
  by_cases pub : (ready && renderOK && decide ((SecretFile.replace .erase parent target (deviceFile b) host).finish = .published)) = true
  · simp only [pub, ite_true, Bool.true_and]
    by_cases ok : (afterOK && unlockOK && live) = true
    · simp only [ok, ite_true, cold_device_only _ hb, true_and]
      have published : (SecretFile.replace .erase parent target (deviceFile b) host).finish = .published := by simpa using (Bool.and_eq_true_iff.mp pub).2
      exact ⟨(AccountRoute.default_logout _ _).1, fun r hr => ⟨published,AccountRoute.every_revocation_bound _ _ _ _ hr⟩⟩
    · simp [ok]
  · simp [Bool.eq_false_iff.mpr pub]

/-- Publication suffices for cold sign-out even if the post-commit callback or
    lock release later rejects and background revocation never begins. -/
theorem publication_clears_all_routes (d old parent target : String) (afterOK unlockOK live : Bool)
    (host : SecretFile.Host) (schedule : List AccountRoute.Attempt)
    (hd : '\n' ∉ d.toList) (ht : SignInExchange.tokenOK old = true)
    (published : (SecretFile.replace .erase parent target (deviceFile d) host).finish = .published) :
    let input := document defaultTag d old
    let out := signOut input input parent target true true afterOK unlockOK live host schedule
    coldRead out.1 = some (d, none) ∧
      (∀ op args ready, accountRequest defaultTag out.1 op args ready = none) ∧
      ((afterOK && unlockOK && live) = false → out.2 = []) := by
  intro input out
  have erased := removal_outcome d old parent target true true afterOK unlockOK host hd ht
  simp [published] at erased
  simp only [out, input, signOut, cold_with_grant _ _ hd ht, erased]
  refine ⟨cold_device_only _ hd, ?_, ?_⟩
  · intro op args ready
    simp [accountRequest,deviceFile, (device_only_parse d hd).2]
  · intro stopped
    simp [stopped]

/-- If a second local writer has already deleted the entry, the captured
    grant can still be revoked once the no-op deletion relinquishes its lock. -/
theorem concurrent_removal (a b old parent target : String) (ready renderOK afterOK unlockOK live : Bool)
    (host : SecretFile.Host) (schedule : List AccountRoute.Attempt) (ha : '\n' ∉ a.toList)
    (hb : '\n' ∉ b.toList) (ht : SignInExchange.tokenOK old = true) :
    signOut (document defaultTag a old) (deviceFile b) parent target
      ready renderOK afterOK unlockOK live host schedule =
      (deviceFile b, if ready && unlockOK && live then
        AccountRoute.revocations ⟨AccountRoute.platform,old⟩ (acLimit.toNat + 1) schedule else []) := by
  simp [signOut, cold_with_grant _ _ ha ht, absent_removal _ _ _ _ _ _ _ _ hb]

/-- A confirmed local login followed by publication of its deletion. No token
    validation or subsequent decoded-token equality is supplied by the caller.
    The last file contains just the same device, even on remote retry exhaustion. -/
theorem login_through_logout (x : SignInExchange.Exchange) (token d parent target : String)
    (prior : Option (CredentialRecordFile.Stored 1)) (ctx : SecretFile.Context)
    (writer eraser : SecretFile.Host) (afterOK unlockOK live : Bool)
    (schedule : List AccountRoute.Attempt) (hd : '\n' ∉ d.toList) (issuer : x.origin = AccountRoute.platform) :
    let loginFile := document defaultTag d token
    let login := SignInExchange.withLocalStore x token prior parent target {ctx with rendered := some loginFile} writer
    SignInExchange.finish login token = .confirmed →
    (SecretFile.replace .erase parent target (deviceFile d) eraser).finish = .published →
    (SecretFile.replace .record parent target loginFile writer).finish = .published ∧
      (signOut loginFile loginFile parent target true true afterOK unlockOK live eraser schedule).1 = deviceFile d ∧
      (∀ op args, accountRequest defaultTag loginFile op args true = some (AccountRoute.build op args token,token)) ∧
      (∀ op args ready, accountRequest defaultTag (deviceFile d) op args ready = none) := by
  intro loginFile login confirmed published
  have valid := (SignInExchange.local_confirmed_iff ..).mp confirmed
  have ht : SignInExchange.tokenOK token = true := by
    have reached := valid.1
    simp [SignInExchange.reachedCommit] at reached
    tauto
  have before := confirmed_fresh_use x token d parent target hd issuer prior ctx writer .profile {} confirmed
  have removed := removal_outcome d token parent target true true afterOK unlockOK eraser hd ht
  simp [published] at removed
  refine ⟨before.1, ?_, fun op args => fresh_account_request _ _ _ hd ht op args, ?_⟩
  · simp only [loginFile, signOut, cold_with_grant _ _ hd ht, removed]
  · intro op args ready
    simp [accountRequest,deviceFile,(device_only_parse d hd).2]

/-- Fill the account record consumed by the existing authorization semantics
    from the cold file. Independent API-key lookup and deployment stay fixed. -/
def coldStores (s : Authorization.Stores) (text : String) : Authorization.Stores :=
  let record := match coldRead text with
    | some (_, some token) => Authorization.Reply.grant ⟨token,⟨AccountRoute.platform,"","","platform.deepseek.com"⟩⟩
    | some (_,none) => .absent
    | none => .failed "storage"
  {s with account := {s.account with record}}

theorem published_authorization_origin (d old parent target : String) (afterOK unlockOK live : Bool)
    (host : SecretFile.Host) (schedule : List AccountRoute.Attempt)
    (hd : '\n' ∉ d.toList) (ht : SignInExchange.tokenOK old = true)
    (published : (SecretFile.replace .erase parent target (deviceFile d) host).finish = .published)
    (s : Authorization.Stores) (parse : String → Option Authorization.Url)
    (connect : String → Option Authorization.Connection) (r : Authorization.Request) (g : Authorization.Issued) :
    let input := document defaultTag d old
    let out := signOut input input parent target true true afterOK unlockOK live host schedule
    (Authorization.authorize parse connect r (coldStores s out.1)).outcome = .grant g →
      g.target.kind = "api-key" ∧ ∃ k, s.key g.target.reference = .grant k ∧ Authorization.validKey k = true ∧
        g.headers = r.headers.eraseDups.map (fun n => (n,authKeyHeader n k)) := by
  intro input out hit
  have cold : coldRead out.1 = some (d, none) :=
    (publication_clears_all_routes d old parent target afterOK unlockOK live host schedule hd ht published).1
  have noRecord : (coldStores s out.1).account.record = .absent := by simp only [coldStores,cold]
  exact Authorization.absent_account_key_only parse connect r (coldStores s out.1) g noRecord hit

end HarnessSecurity.GrantLogout
