import SignInTransport
import FilesTransport

namespace HarnessSecurity.SignInAccountUse
open Pure CredentialRecordFile AccountRoute SignInExchange

/-- VERSION is a decoded JS binary64 value. Only 1.0 satisfies z.literal(1).
    A successful account request also requires the exact configured platform
    string, which is a valid URL. Other issuer spellings never pass equality. -/
def fields (heap : Heap n) (v : Val n) : Option Fields := do
  let rows ← mapping heap v
  let some (.text token) := rows.lookup "token" | none
  let some (.text issuer) := rows.lookup "issuer" | none
  return ⟨recGrantTag,if rows.lookup "version" == some (.number 0x3ff0000000000000) then some 1 else none,
    some token,some issuer⟩

def coldFields (heap : Heap n) (quote : Val n → String) (file : String) (records : Val n) : Option Fields := do
  let rows ← (parse heap quote file records).toOption
  let .grant payload ← rows.lookup signInKey | none
  fields heap payload

/-- The first eligible call, after operation-specific checks. For logout this
    is after local deletion and before background retries. For profile it
    excludes a reply satisfied by the initial-profile cache. -/
def coldSend (heap : Heap n) (quote : Val n → String) (file : String) (records : Val n)
    (op : Op) (args : Arguments) (ready : Bool) : Option AccountRoute.Request := do
  let row ← coldFields heap quote file records
  send op args (stored row) ready

theorem read_evidence (heap : Heap n) (quote : Val n → String) (file : String) (records : Val n)
    (op : Op) (args : Arguments) (ready : Bool) (r : AccountRoute.Request)
    (hit : coldSend heap quote file records op args ready = some r) :
    ready = true ∧ ∃ rows payload props,
      parse heap quote file records = .ok rows ∧ rows.lookup signInKey = some (.grant payload) ∧
      mapping heap payload = some props ∧ props.lookup "version" = some (.number 0x3ff0000000000000) ∧
      props.lookup "issuer" = some (.text platform) ∧ props.lookup "token" = some (.text r.credential.2) ∧
      r.route.origin = recipient op ∧ r.route.redirect = "error" ∧ r.credential.2.isEmpty = false := by
  cases hp : parse heap quote file records with
  | error e => simp [coldSend,coldFields,Except.toOption,hp] at hit
  | ok rows =>
    cases hk : rows.lookup signInKey with
    | none => simp [coldSend,coldFields,Except.toOption,hp,hk] at hit
    | some record =>
      cases record with
      | apiKey k env => simp [coldSend,coldFields,Except.toOption,hp,hk] at hit
      | grant payload =>
        cases hm : mapping heap payload with
        | none => simp [coldSend,coldFields,Except.toOption,hp,hk,fields,hm] at hit
        | some props =>
          cases ht : props.lookup "token" with
          | none => simp [coldSend,coldFields,Except.toOption,hp,hk,fields,hm,ht] at hit
          | some tv =>
            cases tv <;> simp [coldSend,coldFields,Except.toOption,hp,hk,fields,hm,ht] at hit
            rename_i token
            cases hi : props.lookup "issuer" with
            | none => simp [hi] at hit
            | some iv =>
              cases iv <;> simp [hi] at hit
              rename_i issuer
              obtain ⟨live,_,version,origin,tokenEq,notEmpty,dest,redirect,_⟩ :=
                authenticated_fetch _ ⟨"","",""⟩ _ _ _ _ hit
              simp at origin tokenEq
              refine ⟨live,rows,payload,props,rfl,hk,hm,?_,?_,?_,dest,redirect,notEmpty⟩
              · split at version <;> simp_all
              · simp [hi,origin]
              · simp [ht,tokenEq]

private def parseRow (heap : Heap n) (quote : Val n → String) (file : String) : String × Val n →
    Except CredentialRefresh.Diagnostic (String × CredentialRecordFile.Stored n)
  | (k,v) => do address k; pure (k, ← parseOne heap quote file k v)

private theorem lookup_admitted {rows : List (String × Val n)} {parsed : Store n}
    (heap : Heap n) (quote : Val n → String) (file key : String) (entry : Val n) (record : Stored n)
    (ok : rows.mapM (parseRow heap quote file) = .ok parsed)
    (find : rows.lookup key = some entry) (one : parseOne heap quote file key entry = .ok record) :
    parsed.lookup key = some record := by
  induction rows generalizing parsed with
  | nil => simp at find
  | cons pair tail ih =>
    rcases pair with ⟨k,v⟩
    simp only [List.mapM_cons] at ok
    change (do let row ← parseRow heap quote file (k,v); let rest ← tail.mapM (parseRow heap quote file); pure (row :: rest)) = .ok parsed at ok
    generalize htail : tail.mapM (parseRow heap quote file) = tailResult at ok
    simp only [parseRow] at ok
    cases ha : address k with
    | error e => simp [ha,Bind.bind,Except.bind] at ok
    | ok u =>
      cases hval : parseOne heap quote file k v with
      | error e => simp [ha,hval,Bind.bind,Except.bind] at ok
      | ok rv =>
        cases tailResult with
        | error e => simp [ha,hval,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
        | ok results =>
          have eq : (k,rv) :: results = parsed := by
            simpa [ha,hval,Bind.bind,Except.bind,Pure.pure,Except.pure] using ok
          subst parsed
          by_cases same : key = k
          · subst k
            simp at find
            subst v
            simp_all
          · have ne : (key == k) = false := beq_eq_false_iff_ne.mpr same
            simp [List.lookup_cons,ne] at find ⊢
            exact ih htail find

/-- If the complete records section parses, unrelated records can appear on
    either side of this key. Reading back the grant relates its issuer and
    token to the object that SignInExchange wrote. -/
theorem copied_fields (origin token file : String) (dst : Heap m) (f : Fin 1 → Fin m)
    (copy : RecordMutation.Copies (payloadHeap origin token) dst f) (quote : Val m → String)
    (root entry : Val m) (rows : List (String × Val m)) (parsed : Store m)
    (sectionRows : mapping dst root = some rows) (key : rows.lookup signInKey = some entry)
    (ok : parse dst quote file root = .ok parsed)
    (schema : mapping dst entry = some [("kind",.text recGrantTag),("payload",.ref (f 0))]) :
    coldFields dst quote file root = some ⟨recGrantTag,some 1,some token,some origin⟩ := by
  obtain ⟨admitted,contents⟩ := cold_grant origin token file dst f copy quote entry schema
  have normal : (dst (f 0)).kind = .plain := copy.kind 0
  have nonnull : root ≠ .undef ∧ root ≠ .null := by
    cases root <;> simp_all [mapping]
  have allRows : rows.mapM (parseRow dst quote file) = .ok parsed := by
    simp only [parse,nonnull.1,nonnull.2,or_self,↓reduceIte,sectionRows] at ok
    exact ok
  have parsedKey := lookup_admitted dst quote file signInKey entry _ allRows key admitted
  simp [coldFields,Except.toOption,ok,parsedKey,fields,mapping,normal,contents,List.lookup_cons]

private theorem trim_printable (xs : List Char)
    (bound : ∀ c ∈ xs, 33 ≤ c.toNat) :
    xs.dropWhile (fun c => [9,10,13,32].contains c.toNat) = xs := by
  cases xs with
  | nil => rfl
  | cons c cs =>
    have h := bound c List.mem_cons_self
    have clear : ([9,10,13,32] : List Nat).contains c.toNat = false := by simp; omega
    simp only [List.dropWhile_cons,clear,Bool.false_eq_true,↓reduceIte]

theorem native_header_exact (token : String) (ok : tokenOK token = true) :
    FilesTransport.headerValue token = some token := by
  have bounds (c : Char) (mem : c ∈ token.toList) : 33 ≤ c.toNat ∧ c.toNat ≤ 126 := by
    simp [tokenOK,List.all_eq_true,signInTokenChar] at ok
    exact_mod_cast ok.2 c mem
  have bytes : token.toList.all (fun c => decide (c.toNat ≤ 255)) = true := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro c h; exact Nat.le_trans (bounds c h).2 (by decide)
  have clean : token.toList.all (fun c => ![0,10,13].contains c.toNat) = true := by
    simp only [List.all_eq_true]
    intro c h; have low := (bounds c h).1; simp; omega
  have left := trim_printable token.toList (fun c h => (bounds c h).1)
  have right := trim_printable token.toList.reverse (fun c h => (bounds c (by simpa using h)).1)
  unfold FilesTransport.headerValue
  change (do guard (f := Option) (token.toList.all (fun c => decide (c.toNat ≤ 255)))
             let xs := ((token.toList.dropWhile (fun c => [9,10,13,32].contains c.toNat)).reverse.dropWhile
               (fun c => [9,10,13,32].contains c.toNat)).reverse
             guard (xs.all (fun c => ![0,10,13].contains c.toNat))
             return String.ofList xs) = some token
  simp only [bytes,left,right,List.reverse_reverse,clean]
  simp


/-- The built-in runtime trims the right edge first, then the left edge.
    For strings, a code point outside the byte range also has at least one
    UTF-16 code unit outside that range. The remaining units are all bytes. -/
def nativeHeader (s : String) : Option String := do
  let chars := s.toList
  guard (chars.all (fun c => !loginByteOverflow c.toNat))
  let trim := fun (c : Char) => loginHeaderSpace c.toNat
  let body := (chars.reverse.dropWhile trim).reverse.dropWhile trim
  guard (body.all (fun c => !loginHeaderForbidden c.toNat))
  return String.ofList body

theorem runtime_header_exact (token : String) (ok : tokenOK token = true) :
    nativeHeader token = some token ∧ nativeHeader token = FilesTransport.headerValue token := by
  have bounds (c : Char) (mem : c ∈ token.toList) : 33 ≤ c.toNat ∧ c.toNat ≤ 126 := by
    simp [tokenOK,List.all_eq_true,signInTokenChar] at ok
    exact_mod_cast ok.2 c mem
  have untrim (xs : List Char) (good : ∀ c ∈ xs, 33 ≤ c.toNat) :
      xs.dropWhile (fun c => loginHeaderSpace c.toNat) = xs := by
    cases xs with
    | nil => rfl
    | cons c cs =>
      have lo := good c List.mem_cons_self
      have skip : loginHeaderSpace c.toNat = false := by simp [loginHeaderSpace]; omega
      simp only [List.dropWhile_cons,skip,Bool.false_eq_true,↓reduceIte]
  have bytes : token.toList.all (fun c => !loginByteOverflow c.toNat) = true := by
    simp only [List.all_eq_true]; intro c mem; have hi := (bounds c mem).2
    simp [loginByteOverflow]; omega
  have valid : token.toList.all (fun c => !loginHeaderForbidden c.toNat) = true := by
    simp only [List.all_eq_true]; intro c mem; have lo := (bounds c mem).1
    simp [loginHeaderForbidden]; omega
  have h : nativeHeader token = some token := by
    unfold nativeHeader
    simp only [bytes,untrim token.toList.reverse (fun c mem => (bounds c (by simpa using mem)).1),
      List.reverse_reverse, untrim token.toList (fun c mem => (bounds c mem).1),valid]
    simp
  exact ⟨h,h.trans (native_header_exact token ok).symm⟩

/-- A syntactically constructible Fetch credential including the normalized
    value. An empty header and a rejected header are distinguishable. -/
def wireCall (heap : Heap n) (quote : Val n → String) (file : String) (root : Val n)
    (op : Op) (args : Arguments) (ready : Bool) : Option (AccountRoute.Request × String) := do
  let req ← coldSend heap quote file root op args ready
  return (req, ← nativeHeader req.credential.2)

theorem wire_value_iff (heap : Heap n) (quote : Val n → String) (file : String) (root : Val n)
    (op : Op) (args : Arguments) (ready : Bool) (wire : String) :
    (wireCall heap quote file root op args ready).map Prod.snd = some wire ↔
    ready = true ∧ ∃ rows payload props raw,
      parse heap quote file root = .ok rows ∧ rows.lookup signInKey = some (.grant payload) ∧
      mapping heap payload = some props ∧ props.lookup "version" = some (.number 0x3ff0000000000000) ∧
      props.lookup "issuer" = some (.text platform) ∧ props.lookup "token" = some (.text raw) ∧
      raw.isEmpty = false ∧ nativeHeader raw = some wire := by
  constructor
  · intro hit
    cases hs : coldSend heap quote file root op args ready with
    | none => simp [wireCall,hs] at hit
    | some r =>
      obtain ⟨live,rows,payload,props,hp,hk,hm,hv,hi,ht,_,_,good⟩ := read_evidence _ _ _ _ _ _ _ _ hs
      cases hw : nativeHeader r.credential.2 with
      | none => simp [wireCall,hs,hw] at hit
      | some value =>
        have eq : value = wire := by simpa [wireCall,hs,hw] using hit
        exact ⟨live,rows,payload,props,r.credential.2,hp,hk,hm,hv,hi,ht,good,eq ▸ hw⟩
  · rintro ⟨rfl,rows,payload,props,raw,hp,hk,hm,hv,hi,ht,good,hw⟩
    have row : coldFields heap quote file root = some ⟨recGrantTag,some 1,some raw,some platform⟩ := by
      simp [coldFields,Except.toOption,hp,hk,fields,hm,hv,hi,ht]
    have grant : selectGrant (stored ⟨recGrantTag,some 1,some raw,some platform⟩) = some ⟨platform,raw⟩ :=
      (fields_iff ..).mpr ⟨rfl,rfl,rfl,good,rfl,rfl⟩
    simp [wireCall,coldSend,row,send,grant,build,hw]

/-- The decoder takes the exact file text seen by the fresh reader. It
    includes document-version/ref validation before returning the records section. -/
def fromText (decode : String → Option (Heap n × Val n)) (quote : Val n → String)
    (file text : String) (op : Op) (args : Arguments) (ready : Bool) := do
  let (heap,root) ← decode text
  coldSend heap quote file root op args ready

/-- A local login reported as authorized, followed by a cold open of its
    version-one document. The heap-copy premise states exactly what we trust
    of YAML, and the complete records section must pass the stock parser. -/
theorem confirmed_account_use (x : Exchange) (token : String) (prior : Option (CredentialRecordFile.Stored 1))
    (parent file : String) (ctx : SecretFile.Context) (host : SecretFile.Host)
    (issuer : x.origin = platform)
    (done_ : finish (withLocalStore x token prior parent file ctx host) token = .confirmed)
    (dst : Heap m) (f : Fin 1 → Fin m) (copy : RecordMutation.Copies (payloadHeap x.origin token) dst f)
    (quote : Val m → String) (root entry : Val m) (rows : List (String × Val m)) (parsed : Store m)
    (sectionRows : mapping dst root = some rows) (key : rows.lookup signInKey = some entry)
    (ok : parse dst quote file root = .ok parsed)
    (schema : mapping dst entry = some [("kind",.text recGrantTag),("payload",.ref (f 0))])
    (decode : String → Option (Heap m × Val m)) (opened : String)
    (sameBytes : ctx.rendered = some opened) (decoded : decode opened = some (dst,root))
    (op : Op) (args : Arguments) (client : Client) (responses : List (Int × String)) :
    (SecretFile.replace .record parent file opened host).finish = .published ∧
    ∃ r, fromText decode quote file opened op args true = some r ∧
      r.route.origin = recipient op ∧
      (headers client r).filter (fun p => p.1 == "x-dsh-auth-token") = [("x-dsh-auth-token",token)] ∧
      nativeHeader r.credential.2 = some token ∧
      SignInTransport.redirectCandidates r.route.redirect responses = [] := by
  obtain ⟨reached,_,_,_,text,rendered,published⟩ := (local_confirmed_iff ..).mp done_
  have tokenGood : tokenOK token = true := by simp [reachedCommit] at reached; tauto
  have nonempty : token.isEmpty = false := by simp [tokenOK] at tokenGood; simpa using tokenGood.1
  have row := copied_fields x.origin token file dst f copy quote root entry rows parsed sectionRows key ok schema
  have choice : selectGrant (stored ⟨recGrantTag,some 1,some token,some x.origin⟩) = some ⟨platform,token⟩ :=
    (fields_iff ..).mpr ⟨rfl,rfl,rfl,nonempty,congrArg some issuer,rfl⟩
  have dest := destination_and_header op args token
  have eq : text = opened := Option.some.inj (rendered.symm.trans sameBytes)
  refine ⟨eq ▸ published,build op args token,?_,dest.1,only_grant_header ..,?_,?_⟩
  · simp [fromText,decoded,coldSend,row,send,choice]
  · exact (runtime_header_exact token tokenGood).1
  · rw [dest.2.2.1]
    exact SignInTransport.stock_redirects_stop .exchange #[] responses

end HarnessSecurity.SignInAccountUse
