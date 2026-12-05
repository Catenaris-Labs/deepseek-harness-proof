import FilesTransport
import PiJSONWire
import «UploadIndexProgram.types»

namespace HarnessSecurity.UploadIndex
open Pure

@[ext] structure Key where
  scope : String
  variant : String
  deriving BEq, DecidableEq, Repr
structure Row where
  key : Key
  file : String
  expiry : Int
  deriving BEq, DecidableEq, Repr

/-- Time inputs are the safe nonnegative integral millisecond values of this
    deployment. The JS subtraction is exact in that domain. -/
def keyMatches (r : Row) (k : Key) := uploadIndexMatch r.key.scope r.key.variant k.scope k.variant
def fresh (r : Row) (now margin : Int) := uploadIndexFresh r.expiry now margin

theorem matches_iff (r : Row) (k : Key) : keyMatches r k = true ↔ r.key = k := by
  cases r with | mk a _ _ => cases a; cases k; simp [keyMatches,uploadIndexMatch]

def lookup (rows : List Row) (k : Key) (now margin : Int) : Option Row := do
  let r ← rows.find? (fun r => keyMatches r k)
  if fresh r now margin then some r else none

theorem lookup_bound (rows : List Row) (k : Key) (now margin : Int) (r : Row)
    (hit : lookup rows k now margin = some r) :
    r ∈ rows ∧ r.key = k ∧ margin < r.expiry - now := by
  unfold lookup at hit
  cases h : rows.find? (fun x => keyMatches x k) with
  | none => simp [h] at hit
  | some x =>
    by_cases f : fresh x now margin = true <;> simp [h,f] at hit
    subst r
    have matchKey := List.find?_some (p := fun z => keyMatches z k) h
    exact ⟨List.mem_of_find?_eq_some h,(matches_iff ..).mp matchKey,by simpa [fresh,uploadIndexFresh] using f⟩

structure Commit where
  rows : List Row
  result : Row
  accepted : Bool

def commit (rows : List Row) (candidate : Row) (now margin : Int) : Commit :=
  match rows.find? (fun r => keyMatches r candidate.key && fresh r now margin) with
  | some old => ⟨rows,old,false⟩
  | none =>
    let keep := rows.filter fun r => uploadIndexRetain (fresh r now margin)
      r.key.scope r.key.variant candidate.key.scope candidate.key.variant
    ⟨keep ++ [candidate],candidate,true⟩

theorem commit_winner (rows : List Row) (c : Row) (now margin : Int) :
    let w := commit rows c now margin
    w.result.key = c.key ∧ w.result ∈ w.rows ∧
    (if w.accepted then w.result = c else w.result ∈ rows ∧ margin < w.result.expiry - now) := by
  unfold commit
  split
  · rename_i r h
    obtain ⟨key,live⟩ := Bool.and_eq_true_iff.mp (List.find?_some (p := fun z => keyMatches z c.key && fresh z now margin) h)
    exact ⟨(matches_iff ..).mp key,List.mem_of_find?_eq_some h,List.mem_of_find?_eq_some h,
      by simpa [fresh,uploadIndexFresh] using live⟩
  · simp

def remove (rows : List Row) (scope : String) (generations : List (String × String)) :=
  let invalidated := generations.map (fun p => uploadIndexGeneration p.1 p.2)
  rows.filter fun r => !(r.key.scope == scope && invalidated.contains (uploadIndexGeneration r.key.variant r.file))

def clearScope (rows : List Row) (scope : String) := rows.filter fun r => r.key.scope != scope

theorem remove_exact (rows : List Row) (scope : String) (gs : List (String × String)) (r : Row) :
    r ∈ remove rows scope gs ↔ r ∈ rows ∧ (r.key.scope = scope →
      ∀ p ∈ gs, uploadIndexGeneration p.1 p.2 ≠ uploadIndexGeneration r.key.variant r.file) := by
  by_cases h : r.key.scope = scope <;> simp [remove,h]

inductive Mutation
  | publish (candidate : Row) (now margin : Int)
  | invalidate (scope : String) (gs : List (String × String))
  | clear (scope : String)
  | emptyIndex

def step (rows : List Row) : Mutation → List Row
  | .publish c n m => (commit rows c n m).rows
  | .invalidate s gs => remove rows s gs
  | .clear s => clearScope rows s
  | .emptyIndex => []

def offered : Mutation → Option Row
  | .publish c _ _ => some c
  | _ => none

/-- A history is ordered by successful, serialized index mutations. A load
    treated as empty can discard previous evidence; it cannot invent rows. -/
theorem history_origin (initial : List Row) (ops : List Mutation) (r : Row)
    (seen : r ∈ ops.foldl step initial) :
    r ∈ initial ∨ r ∈ ops.filterMap offered := by
  induction ops generalizing initial with
  | nil => exact Or.inl seen
  | cons op rest ih =>
    rcases ih (step initial op) seen with first | later
    · cases op with
      | publish c n m =>
        simp only [step,commit] at first
        split at first
        · exact Or.inl first
        · simp at first
          rcases first with old | eq
          · exact Or.inl old.1
          · simp [offered,eq]
      | invalidate s gs => exact Or.inl (List.mem_filter.mp first).1
      | clear s => exact Or.inl (List.mem_filter.mp first).1
      | emptyIndex => simp [step] at first
    · apply Or.inr
      exact List.mem_filterMap.mpr (by obtain ⟨a,mem,ok⟩ := List.mem_filterMap.mp later; exact ⟨a,List.mem_cons_of_mem _ mem,ok⟩)

def headerText (headers : Authorization.Headers) :=
  "[" ++ String.intercalate "," (headers.map (fun (name,value) =>
    "[" ++ PiJSONWire.quote name ++ "," ++ PiJSONWire.quote value ++ "]")) ++ "]"

/-- Stock grants have a single header, so localeCompare is never called.
    digest is Node's SHA-256 on the UTF-8 encoding of this preimage. -/
def stockKey (digest : String → String) (headers : Authorization.Headers) (variant : String) : Key :=
  ⟨digest (inferenceApiRoot ++ String.singleton (Char.ofNat 0) ++ headerText headers),variant⟩

def cached (digest : String → String) (grant : Authorization.Reply Authorization.Issued)
    (rows : List Row) (variant : String) (now margin : Int) : Option Row := do
  match grant with
  | .grant g => lookup rows (stockKey digest g.headers variant) now margin
  | _ => none

theorem credential_bound_hit (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (ref : String) (stores : Authorization.Stores) (digest : String → String) (variant : String)
    (initial : List Row) (ops : List Mutation) (now margin : Int) (r : Row)
    (hit : cached digest (Inference.stockGrant route parse ref stores).outcome
      (ops.foldl step initial) variant now margin = some r) :
    ∃ g, (Inference.stockGrant route parse ref stores).outcome = .grant g ∧
      r.key = stockKey digest g.headers variant ∧ margin < r.expiry - now ∧
      (r ∈ initial ∨ r ∈ ops.filterMap offered) := by
  cases issued : (Inference.stockGrant route parse ref stores).outcome with
  | absent | failed _ => simp [cached,issued] at hit
  | grant g =>
    have h := lookup_bound _ _ _ _ _ (by simpa [cached,issued] using hit)
    exact ⟨g,rfl,h.2.1,h.2.2,history_origin _ _ _ h.1⟩

theorem retained_other_live (rows : List Row) (c r : Row) (now margin : Int)
    (mem : r ∈ rows) (other : r.key ≠ c.key) (live : fresh r now margin = true) :
    r ∈ (commit rows c now margin).rows := by
  have different : ¬(r.key.scope = c.key.scope ∧ r.key.variant = c.key.variant) :=
    fun ⟨a,b⟩ => other (Key.ext a b)
  unfold commit
  split
  · exact mem
  · simp [List.mem_filter,mem,live,uploadIndexRetain]
    grind

theorem stale_only (rows : List Row) (r : Row) (old : String) (mem : r ∈ rows)
    (newer : r.file ≠ old) :
    r ∈ remove rows r.key.scope [(r.key.variant,old)] := by
  apply (remove_exact ..).mpr
  simp [mem,uploadIndexGeneration,Ne.symm newer]

/-- Model an in-flight shared object by its fresh identity. cancel/cleanup
    operates on that identity, including after a replacement was installed. -/
structure Shared where
  id : Nat
  key : Key
  aborted : Bool
  deriving DecidableEq
abbrev Table := Key → Option Shared

def install (t : Table) (k : Key) (a : Shared) : Table := fun j => if j = k then some a else t j
def settle (t : Table) (k : Key) (id : Nat) : Table := fun j =>
  if j = k && (t k).any (fun x => x.id == id) then none else t j

inductive Decision
  | hit (row : Row)
  | skipped
  | join (active : Shared)
  | start (active : Shared)
  deriving DecidableEq

def choose (rows : List Row) (now margin : Int) (t : Table) (k : Key) (backoff : Bool) (id : Nat) :
    Table × Decision :=
  match lookup rows k now margin with
  | some r => (t,.hit r)
  | none => if backoff then (t,.skipped) else
    match (t k).filter (fun a => !a.aborted) with
    | some a => (t,.join a)
    | none =>
      let a := Shared.mk id k false
      (install t k a,.start a)

def Bound (t : Table) := ∀ k a, t k = some a → a.key = k

theorem choose_preserves (rows : List Row) (now margin : Int) (t : Table) (k : Key) (b : Bool)
    (id : Nat) (prior : Bound t) :
    let result := choose rows now margin t k b id
    Bound result.1 ∧ (match result.2 with | .hit r => r.key = k | .join a | .start a => a.key = k | .skipped => True) := by
  unfold choose
  split
  · rename_i r hit
    exact ⟨prior,(lookup_bound _ _ _ _ _ hit).2.1⟩
  · split
    · exact ⟨prior,True.intro⟩
    · split
      · rename_i a present
        have found : t k = some a := (Option.filter_eq_some_iff.mp present).1
        exact ⟨prior,prior k a found⟩
      · refine ⟨?_,rfl⟩
        intro j a found
        by_cases eq : j = k
        · simp [install,eq] at found
          subst a
          exact eq.symm
        · exact prior j a (by simpa [install,eq] using found)

theorem late_settlement (t : Table) (k : Key) (replacement : Shared) (old : Nat)
    (different : replacement.id ≠ old) :
    settle (install t k replacement) k old = install t k replacement := by
  funext j
  simp [settle,install,different]

theorem settle_preserves (t : Table) (k : Key) (id : Nat) (prior : Bound t) : Bound (settle t k id) := by
  intro j a found
  simp only [settle] at found
  split at found
  · contradiction
  · exact prior j a found

theorem key_origin (parse : String → Option Authorization.Url) (ref : String) (s : Authorization.Stores)
    (digest : String → String) (v : String) (initial : List Row) (ops : List Mutation)
    (now margin : Int) (r : Row) (hit : cached digest (Inference.stockGrant .key parse ref s).outcome
      (ops.foldl step initial) v now margin = some r) :
    ∃ key, s.key ref = .grant key ∧ Authorization.validKey key = true ∧
      r.key = stockKey digest [("x-api-key",key)] v ∧ (r ∈ initial ∨ r ∈ ops.filterMap offered) := by
  obtain ⟨g,ok,bound,_,origin⟩ := credential_bound_hit _ _ _ _ _ _ _ _ _ _ _ hit
  obtain ⟨key,read,valid,headers⟩ := ModelListing.key_header_from_storeAt parse inferenceBase
    ⟨inferenceBase,ref⟩ s g ok
  exact ⟨key,read,valid,headers ▸ bound,origin⟩

theorem account_origin (parse : String → Option Authorization.Url) (ref : String) (s : Authorization.Stores)
    (digest : String → String) (v : String) (initial : List Row) (ops : List Mutation)
    (now margin : Int) (r : Row) (hit : cached digest (Inference.stockGrant .account parse ref s).outcome
      (ops.foldl step initial) v now margin = some r) :
    ∃ token, s.account.record = .grant token ∧
      authIssuerDenied s.account.inference token.issuer.hostname token.issuer.origin s.account.platform = false ∧
      r.key = stockKey digest [("x-dsh-auth-token",token.token)] v ∧ (r ∈ initial ∨ r ∈ ops.filterMap offered) := by
  obtain ⟨g,ok,bound,_,origin⟩ := credential_bound_hit _ _ _ _ _ _ _ _ _ _ _ hit
  obtain ⟨token,_,read,_,_,_,_,_,issuer,headers⟩ := ModelListing.account_header_from_storeAt parse inferenceBase
    ⟨inferenceBase,ref⟩ s g ok
  exact ⟨token,read,issuer,headers ▸ bound,origin⟩

/-- The payload describes a successful POST reply. The candidate scope and
    variant come from the shared operation that issued it, never the reply. -/
structure Remote where
  file : String
  expiry : Int

structure Reference where
  row : Row
  uploaded : Bool
  duplicateDelete : Option String

def finishShared (a : Shared) (remote : Remote) (disk : List Row) (now margin : Int) : Reference :=
  let candidate := Row.mk a.key remote.file remote.expiry
  let w := commit disk candidate now margin
  ⟨w.result,w.accepted,if w.accepted then none else some candidate.file⟩

def resolve (d : Decision) (remote : Remote) (disk : List Row) (now margin : Int) : Option Reference :=
  match d with
  | .skipped => none
  | .hit r => some ⟨r,false,none⟩
  | .join a | .start a => some (finishShared a remote disk now margin)

theorem completed_bound (a : Shared) (remote : Remote) (disk : List Row) (now margin : Int) :
    let r := finishShared a remote disk now margin
    r.row.key = a.key ∧ (r.row ∈ disk ∨ r.row = ⟨a.key,remote.file,remote.expiry⟩) ∧
    r.duplicateDelete = if r.uploaded then none else some remote.file := by
  have winner := commit_winner disk ⟨a.key,remote.file,remote.expiry⟩ now margin
  simp only [finishShared]
  refine ⟨winner.1,?_,True.intro⟩
  have outcome := winner.2.2
  split at outcome
  · exact Or.inr outcome
  · exact Or.inl outcome.1

/-- The file id copied into the image block for this retained attachment.
    The two index snapshots can differ arbitrarily between the first read
    and a successful locked publish, including on a joined operation. -/
def image (grant : Authorization.Reply Authorization.Issued) (digest : String → String) (v : String)
    (first last : List Row) (readTime commitTime margin : Int) (t : Table) (b : Bool) (id : Nat)
    (remote : Remote) : Option Reference := do
  let .grant g := grant | none
  let k := stockKey digest g.headers v
  resolve (choose first readTime margin t k b id).2 remote last commitTime margin

theorem image_provenance (g : Authorization.Issued) (digest : String → String) (v : String)
    (first last : List Row) (readTime commitTime margin : Int) (t : Table) (bound : Bound t)
    (b : Bool) (id : Nat) (remote : Remote) (r : Reference)
    (returned : image (.grant g) digest v first last readTime commitTime margin t b id remote = some r) :
    let k := stockKey digest g.headers v
    r.row.key = k ∧ (r.row ∈ first ∨ r.row ∈ last ∨ r.row = ⟨k,remote.file,remote.expiry⟩) := by
  let k := stockKey digest g.headers v
  change resolve (choose first readTime margin t k b id).2 remote last commitTime margin = some r at returned
  have binding := (choose_preserves first readTime margin t k b id bound).2
  cases d : (choose first readTime margin t k b id).2 with
  | skipped => simp [d,resolve] at returned
  | hit row =>
    have mem : row ∈ first := by
      unfold choose at d
      split at d
      · rename_i stored found
        simp at d
        subst row
        exact (lookup_bound _ _ _ _ _ found).1
      · split at d <;> simp_all
        split at d <;> contradiction
    simp [d,resolve] at returned
    subst r
    exact ⟨by simpa [d] using binding,Or.inl mem⟩
  | join active | start active =>
    have eq : active.key = k := by simpa [d] using binding
    simp [d,resolve] at returned
    subst r
    have h := completed_bound active remote last commitTime margin
    exact ⟨h.1.trans eq,Or.inr (by simpa [eq] using h.2.1)⟩

/-- The SHA-256 hex scope and validated variant IDs have fixed lengths.
    The actual NUL-separated JS Map/Set key therefore distinguishes both
    parts even if the opaque provider file id itself contains a separator. -/
theorem composite_key_injective (a b x y : String) (width : a.toList.length = b.toList.length)
    (same : uploadIndexGeneration a x = uploadIndexGeneration b y) : a = b ∧ x = y := by
  have chars := congrArg String.toList same
  simp only [uploadIndexGeneration,String.toList_append,List.append_assoc] at chars
  have left := congrArg (List.take a.toList.length) chars
  simp only [List.take_left] at left
  rw [width,List.take_left] at left
  have ab : a = b := by simpa using congrArg String.ofList left
  subst b
  exact ⟨rfl,by simpa [uploadIndexGeneration] using same⟩

def releasePacket (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (rows : List Row) (variant : String) (now margin : Int) : Option FilesTransport.Packet := do
  let r ← cached digest grant rows variant now margin
  FilesTransport.dispatch grant (.delete (some r.file))

theorem release_recipient (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (ref : String) (stores : Authorization.Stores) (digest : String → String) (variant : String)
    (rs : List Row) (now margin : Int) (p : FilesTransport.Packet)
    (sent : releasePacket (Inference.stockGrant route parse ref stores).outcome digest rs variant now margin = some p) :
    ∃ r ∈ rs, ∃ g, (Inference.stockGrant route parse ref stores).outcome = .grant g ∧
      r.key = stockKey digest g.headers variant ∧ margin < r.expiry - now ∧
      p.url = inferenceApiRoot ++ filedeletePath ++ FilesTransport.encode false r.file ∧
      p.httpMethod = "DELETE" ∧ p.redirect = "error" := by
  let grant := (Inference.stockGrant route parse ref stores).outcome
  change (cached digest grant rs variant now margin >>= fun r => FilesTransport.dispatch grant (.delete (some r.file))) = some p at sent
  obtain ⟨r,hit,post⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨g,issued,key,live,origin⟩ := credential_bound_hit route parse ref stores digest variant rs [] now margin r hit
  have ok : grant = .grant g := issued
  cases hdr : FilesTransport.normalized g.headers <;>
    simp [ok,FilesTransport.dispatch,FilesTransport.prepare,FilesTransport.resource,hdr] at post
  subst p
  exact ⟨r,by simpa using origin,g,issued,key,live,by simp [String.append_assoc],rfl,rfl⟩

/-- One completed worker's observation. versions is the request's retained
    attachment-to-variant map. The store's two reads may see different disk
    generations. The caller copies only the resulting file id into Messages. -/
structure Worker where
  attachment : String
  first : List Row
  last : List Row
  table : Table
  backoff : Bool
  id : Nat
  now : Int
  committedAt : Int
  margin : Int
  remote : Remote

def resolved (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (versions : String → Option String) (w : Worker) : Option (String × Reference) := do
  let v ← versions w.attachment
  let r ← image grant digest v w.first w.last w.now w.committedAt w.margin w.table w.backoff w.id w.remote
  return (w.attachment,r)

/-- RequestFiles collects successful attachment lookups before serialization.
    Last completion wins if a key appears more than once. -/
def pickFile {α : Type} (run : α → Option (String × Reference)) (workers : List α)
    (attachment : String) : Option String := do
  let results ← workers.mapM run
  let pair ← results.reverse.find? (fun pair => pair.1 == attachment)
  return pair.2.row.file

private theorem picked_worker {α : Type} (run : α → Option (String × Reference)) (workers : List α)
    (attachment file : String) (wire : pickFile run workers attachment = some file) :
    ∃ w ∈ workers, ∃ r, run w = some (attachment,r) ∧ r.row.file = file := by
  unfold pickFile at wire
  obtain ⟨results,allOK,tail⟩ := Option.bind_eq_some_iff.mp wire
  obtain ⟨⟨keyName,ref⟩,found,eq⟩ := Option.bind_eq_some_iff.mp tail
  have name : keyName = attachment := by
    simpa using List.find?_some (p := fun p : String × Reference => p.1 == attachment) found
  subst keyName
  have member := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
  have origin (ws : List α) (rs : List (String × Reference))
      (ok : ws.mapM run = some rs) (mem : (attachment,ref) ∈ rs) :
      ∃ w ∈ ws, run w = some (attachment,ref) := by
    induction ws generalizing rs with
    | nil => simp_all
    | cons w rest ih =>
      cases h : run w with
      | none => simp [List.mapM_cons,h] at ok
      | some pair =>
        cases done : rest.mapM run with
        | none => simp [List.mapM_cons,h,done] at ok
        | some ts =>
          simp [List.mapM_cons,h,done] at ok
          subst rs
          rcases List.mem_cons.mp mem with same | later
          · exact ⟨w,by simp,by simp [h,same]⟩
          · obtain ⟨a,m,hit⟩ := ih ts done later
            exact ⟨a,List.mem_cons_of_mem _ m,hit⟩
  obtain ⟨w,m,res⟩ := origin workers results allOK member
  exact ⟨w,m,ref,res,by simpa using eq⟩

def wireFile (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (versions : String → Option String) (completed : List Worker) (attachment : String) : Option String :=
  pickFile (resolved grant digest versions) completed attachment

theorem wire_file_origin (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (versions : String → Option String) (workers : List Worker) (attachment file : String)
    (bound : ∀ w ∈ workers, Bound w.table)
    (wire : wireFile grant digest versions workers attachment = some file) :
    ∃ w ∈ workers, ∃ v g row, versions attachment = some v ∧ grant = .grant g ∧
      w.attachment = attachment ∧ row.key = stockKey digest g.headers v ∧ row.file = file ∧
      (row ∈ w.first ∨ row ∈ w.last ∨ row = ⟨row.key,w.remote.file,w.remote.expiry⟩) := by
  obtain ⟨w,m,ref,res,eq⟩ := picked_worker _ _ _ _ wire
  unfold resolved at res
  obtain ⟨v,version,rest⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨rr,im,ident⟩ := Option.bind_eq_some_iff.mp rest
  simp at ident
  obtain ⟨ha,rfl⟩ := ident
  cases grant with
  | absent | failed _ => simp [image] at im
  | grant g =>
    obtain ⟨key,source⟩ := image_provenance _ _ _ _ _ _ _ _ _ (bound w m) _ _ _ _ im
    refine ⟨w,m,v,g,rr.row,ha ▸ version,rfl,ha,key,by simpa using eq,?_⟩
    simpa only [key] using source

/-- The headers used to derive the namespace of a serialized image belong
    to the credential selected by the fixed local inference route. -/
def selectedHeaders (route : ModelListing.Route) (s : Authorization.Stores) (ref : String)
    (h : Authorization.Headers) : Prop :=
  match route with
  | .key => ∃ key, s.key ref = .grant key ∧ Authorization.validKey key = true ∧ h = [("x-api-key",key)]
  | .account => ∃ token, s.account.record = .grant token ∧
      authIssuerDenied s.account.inference token.issuer.hostname token.issuer.origin s.account.platform = false ∧
      h = [("x-dsh-auth-token",token.token)]

theorem stock_wire_origin (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (ref : String) (s : Authorization.Stores) (digest : String → String)
    (versions : String → Option String) (workers : List Worker) (attachment file : String)
    (bound : ∀ w ∈ workers, Bound w.table)
    (wire : wireFile (Inference.stockGrant route parse ref s).outcome digest versions workers attachment = some file) :
    ∃ w ∈ workers, ∃ v h row, versions attachment = some v ∧ selectedHeaders route s ref h ∧
      w.attachment = attachment ∧ row.key = stockKey digest h v ∧ row.file = file ∧
      (row ∈ w.first ∨ row ∈ w.last ∨ row = ⟨row.key,w.remote.file,w.remote.expiry⟩) := by
  obtain ⟨w,m,v,g,row,version,issued,name,key,fileEq,origin⟩ :=
    wire_file_origin _ _ _ _ _ _ bound wire
  refine ⟨w,m,v,g.headers,row,version,?_,name,key,fileEq,origin⟩
  cases route with
  | key => exact ModelListing.key_header_from_storeAt parse inferenceBase ⟨inferenceBase,ref⟩ s g issued
  | account =>
    obtain ⟨t,_,read,_,_,_,_,_,issuer,headers⟩ :=
      ModelListing.account_header_from_storeAt parse inferenceBase ⟨inferenceBase,ref⟩ s g issued
    exact ⟨t,read,issuer,headers⟩

/-- Fields observed after a successful HTTP reply with a JSON object body.
    For size and creation time, none covers a nonnumeric or unsafe value.
    created is floor(Date.parse(created_at)/1000) in seconds. -/
structure Metadata where
  id : Option String
  fileType : Bool
  mimeString : Bool
  size : Option Int
  created : Option Int
  name : Option String

structure Post where
  headers : Authorization.Headers
  variant : String
  upload : FilesTransport.Upload
  reply : Option Metadata

def candidate (digest : String → String) (x : Post) : Option Row := do
  let _ ← FilesTransport.prepare x.headers (.upload x.upload)
  let m ← x.reply
  let size := m.size.getD 0
  let created := m.created.getD 0
  if uploadMetaRejected m.id.isSome (m.id.getD "").isEmpty m.fileType m.mimeString
      m.size.isSome m.size.isSome size m.created.isSome created m.name.isSome (m.name.getD "").isEmpty ||
      uploadSizeMismatch size x.upload.bytes.size then none
  else
    let seconds ← x.upload.expiry
    return ⟨stockKey digest x.headers x.variant,m.id.getD "",uploadMillis (uploadExpiry created seconds)⟩

theorem candidate_receipt (digest : String → String) (x : Post) (r : Row)
    (ok : candidate digest x = some r) :
    ∃ p m seconds, FilesTransport.prepare x.headers (.upload x.upload) = some p ∧
      x.reply = some m ∧ x.upload.expiry = some seconds ∧ m.id = some r.file ∧ r.file ≠ "" ∧
      m.size = some (x.upload.bytes.size : Int) ∧ m.fileType = true ∧ m.mimeString = true ∧
      r.key = stockKey digest x.headers x.variant ∧
      r.expiry = ((m.created.getD 0) + seconds) * 1000 := by
  unfold candidate at ok
  obtain ⟨p,sent,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨m,reply,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · contradiction
  · rename_i valid
    obtain ⟨seconds,expires,recordEq⟩ := Option.bind_eq_some_iff.mp rest
    simp at recordEq
    subst r
    simp [uploadMetaRejected,uploadSizeMismatch] at valid
    obtain ⟨⟨idPresent,idValue,fileType,mime,sizePresent,_⟩,sameSize⟩ := valid
    refine ⟨p,m,seconds,sent,reply,expires,?_,idValue,?_,fileType,mime,rfl,rfl⟩
    · cases hi : m.id <;> simp_all
    · cases hs : m.size <;> simp_all

/-- Newest first, so an event's tail is precisely the already-committed
    state observed under the lock. A failed request or decode cannot publish. -/
inductive IndexEvent
  | post (exchange : Post) (now margin : Int)
  | invalidate (scope : String) (generations : List (String × String))
  | clear (scope : String)
  | emptyIndex

def replay (digest : String → String) : List IndexEvent → List Row
  | [] => []
  | .post x n m :: past =>
    let rows := replay digest past
    match candidate digest x with
    | none => rows
    | some c => (commit rows c n m).rows
  | .invalidate s gs :: past => remove (replay digest past) s gs
  | .clear s :: past => clearScope (replay digest past) s
  | .emptyIndex :: _ => []

/-- The exact earlier POST won its lock-protected commit. A later losing
    attempt with the same provider id does not explain a stored row. -/
def Published (digest : String → String) (history : List IndexEvent) (x : Post) (r : Row) : Prop :=
  ∃ later earlier now margin, history = later ++ .post x now margin :: earlier ∧
    candidate digest x = some r ∧ (commit (replay digest earlier) r now margin).accepted = true

private theorem published_later (digest : String → String) (later h : List IndexEvent) (x : Post) (r : Row)
    (found : Published digest h x r) : Published digest (later ++ h) x r := by
  obtain ⟨between,earlier,n,m,rfl,cand,won⟩ := found
  exact ⟨later ++ between,earlier,n,m,by simp,cand,won⟩

theorem clean_index_origin (digest : String → String) (history : List IndexEvent) (r : Row)
    (present : r ∈ replay digest history) : ∃ x, Published digest history x r := by
  induction history with
  | nil => simp [replay] at present
  | cons event past ih =>
    have old (mem : r ∈ replay digest past) : ∃ x, Published digest (event :: past) x r := by
      obtain ⟨x,h⟩ := ih mem
      exact ⟨x,published_later digest [event] past x r h⟩
    cases event with
    | invalidate s gs => exact old (List.mem_filter.mp present).1
    | clear s => exact old (List.mem_filter.mp present).1
    | emptyIndex => simp [replay] at present
    | post x n m =>
      cases c : candidate digest x with
      | none => exact old (by simpa [replay,c] using present)
      | some row =>
        simp only [replay,c,commit] at present
        split at present
        · exact old present
        · rename_i miss
          simp at present
          rcases present with h | eq
          · exact old h.1
          · subst r
            exact ⟨x,[],past,n,m,rfl,c,by simp [commit,miss]⟩

/-- A worker observes two prefixes of one serialized disk history. On a
    joined operation, post is the shared uploader's HTTP exchange. -/
structure RecordedWorker where
  attachment : String
  before : List IndexEvent
  during : List IndexEvent
  table : Table
  backoff : Bool
  id : Nat
  now : Int
  committedAt : Int
  margin : Int
  post : Option Post

def RecordedWorker.history (w : RecordedWorker) : List IndexEvent :=
  w.post.toList.map (fun x => .post x w.committedAt w.margin) ++ (w.during ++ w.before)

def sharedReply (digest : String → String) (w : RecordedWorker) (active : Shared) : Option Reference := do
  let post ← w.post
  let c ← candidate digest post
  -- A recorded exchange describes the operation that was actually joined or started.
  guard (c.key = active.key)
  return finishShared active ⟨c.file,c.expiry⟩ (replay digest (w.during ++ w.before)) w.committedAt w.margin

def recordedImage (digest : String → String) (k : Key) (w : RecordedWorker) : Option Reference :=
  match (choose (replay digest w.before) w.now w.margin w.table k w.backoff w.id).2 with
  | .skipped => none
  | .hit r => some ⟨r,false,none⟩
  | .start a | .join a => sharedReply digest w a

private theorem shared_history_row (digest : String → String) (w : RecordedWorker) (a : Shared) (r : Reference)
    (ok : sharedReply digest w a = some r) : r.row.key = a.key ∧ r.row ∈ replay digest w.history := by
  unfold sharedReply at ok
  obtain ⟨x,px,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,cx,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases matchKey : c.key = a.key
  · simp [matchKey] at rest
    subst r
    have same : (⟨a.key,c.file,c.expiry⟩ : Row) = c := by cases c; simp_all
    have winner := commit_winner (replay digest (w.during ++ w.before)) c w.committedAt w.margin
    simpa [finishShared,same,RecordedWorker.history,px,replay,cx,matchKey] using And.intro winner.1 winner.2.1
  · simp [matchKey] at rest

theorem recorded_image_origin (digest : String → String) (k : Key) (w : RecordedWorker)
    (r : Reference) (bound : Bound w.table) (ok : recordedImage digest k w = some r) :
    r.row.key = k ∧ ∃ x, Published digest w.history x r.row := by
  have binding := (choose_preserves (replay digest w.before) w.now w.margin w.table k w.backoff w.id bound).2
  unfold recordedImage at ok
  split at ok
  · contradiction
  · rename_i row choice
    simp at ok
    subst r
    have looked : row ∈ replay digest w.before := by
      unfold choose at choice
      split at choice
      · rename_i stored hit
        simp at choice
        subst row
        exact (lookup_bound _ _ _ _ _ hit).1
      · split at choice <;> simp_all
        split at choice <;> contradiction
    obtain ⟨x,p⟩ := clean_index_origin _ _ _ looked
    refine ⟨by simpa [choice] using binding,x,?_⟩
    exact published_later _ _ _ _ _ (published_later _ w.during _ _ _ p)
  · rename_i a choice
    have h := shared_history_row _ _ _ _ ok
    exact ⟨h.1.trans (by simpa [choice] using binding),clean_index_origin _ _ _ h.2⟩
  · rename_i a choice
    have h := shared_history_row _ _ _ _ ok
    exact ⟨h.1.trans (by simpa [choice] using binding),clean_index_origin _ _ _ h.2⟩

def recordedResult (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (versions : String → Option String) (w : RecordedWorker) : Option (String × Reference) := do
  let .grant g := grant | none
  let v ← versions w.attachment
  let r ← recordedImage digest (stockKey digest g.headers v) w
  return (w.attachment,r)

/-- Forget response and publication evidence to recover the earlier two-snapshot
    worker. The fallback remote is unreachable on a successful uncached path. -/
def RecordedWorker.forget (digest : String → String) (w : RecordedWorker) : Worker :=
  let remote := ((w.post.bind (candidate digest)).map (fun c => Remote.mk c.file c.expiry)).getD ⟨"",0⟩
  ⟨w.attachment,replay digest w.before,replay digest (w.during ++ w.before),
    w.table,w.backoff,w.id,w.now,w.committedAt,w.margin,remote⟩

private theorem forget_shared (digest : String → String) (w : RecordedWorker) (a : Shared) (r : Reference)
    (ok : sharedReply digest w a = some r) :
    finishShared a (w.forget digest).remote (replay digest (w.during ++ w.before)) w.committedAt w.margin = r := by
  unfold sharedReply at ok
  obtain ⟨x,receipt,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,hasRow,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases eq : c.key = a.key <;> simp [eq] at rest
  simpa [RecordedWorker.forget,receipt,hasRow] using rest

theorem forget_recorded_result (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (versions : String → Option String) (w : RecordedWorker) (pair : String × Reference)
    (ok : recordedResult grant digest versions w = some pair) :
    resolved grant digest versions (w.forget digest) = some pair := by
  cases grant with
  | absent | failed _ => simp [recordedResult] at ok
  | grant g =>
    obtain ⟨v,version,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,seen,assigned⟩ := Option.bind_eq_some_iff.mp rest
    simp at assigned
    subst pair
    have im : resolve (choose (replay digest w.before) w.now w.margin w.table
        (stockKey digest g.headers v) w.backoff w.id).2 (w.forget digest).remote
        (replay digest (w.during ++ w.before)) w.committedAt w.margin = some r := by
      unfold recordedImage at seen
      split at seen <;> rename_i choice
      · contradiction
      · simpa [choice,resolve] using seen
      · simp [choice,resolve,forget_shared _ _ _ _ seen]
      · simp [choice,resolve,forget_shared _ _ _ _ seen]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨v,version,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨r,im,rfl⟩

theorem recorded_refines_wire (grant : Authorization.Reply Authorization.Issued) (digest : String → String)
    (versions : String → Option String) (workers : List RecordedWorker) (attachment file : String)
    (wire : pickFile (recordedResult grant digest versions) workers attachment = some file) :
    wireFile grant digest versions (workers.map (RecordedWorker.forget digest)) attachment = some file := by
  obtain ⟨pairs,complete,selected⟩ := Option.bind_eq_some_iff.mp wire
  have lift (ws : List RecordedWorker) (rs : List (String × Reference))
      (ok : ws.mapM (recordedResult grant digest versions) = some rs) :
      (ws.map (RecordedWorker.forget digest)).mapM (resolved grant digest versions) = some rs := by
    induction ws generalizing rs with
    | nil => simpa using ok
    | cons w rest ih =>
      cases h : recordedResult grant digest versions w with
      | none => simp [List.mapM_cons,h] at ok
      | some p =>
        cases done : rest.mapM (recordedResult grant digest versions) with
        | none => simp [List.mapM_cons,h,done] at ok
        | some more =>
          simp [List.mapM_cons,h,done] at ok
          simp [List.mapM_cons,forget_recorded_result _ _ _ _ _ h,ih _ done,ok]
  exact Option.bind_eq_some_iff.mpr ⟨pairs,lift workers pairs complete,selected⟩

theorem wire_accepted_post (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (ref : String) (stores : Authorization.Stores) (digest : String → String) (versions : String → Option String)
    (workers : List RecordedWorker) (attachment file : String) (bound : ∀ w ∈ workers, Bound w.table)
    (wire : pickFile (recordedResult (Inference.stockGrant route parse ref stores).outcome digest versions)
      workers attachment = some file) :
    ∃ w ∈ workers, ∃ x row h v m p, w.attachment = attachment ∧ versions attachment = some v ∧
      selectedHeaders route stores ref h ∧ Published digest w.history x row ∧
      stockKey digest x.headers x.variant = stockKey digest h v ∧ row.file = file ∧
      FilesTransport.prepare x.headers (.upload x.upload) = some p ∧
      x.reply = some m ∧ m.id = some file ∧ m.size = some (x.upload.bytes.size : Int) := by
  obtain ⟨w,mem,r,res,fileEq⟩ := picked_worker _ _ _ _ wire
  cases granted : (Inference.stockGrant route parse ref stores).outcome with
  | absent | failed _ => simp [recordedResult,granted] at res
  | grant g =>
    simp only [recordedResult,granted] at res
    obtain ⟨v,version,rest⟩ := Option.bind_eq_some_iff.mp res
    obtain ⟨out,img,pair⟩ := Option.bind_eq_some_iff.mp rest
    simp at pair
    obtain ⟨name,rfl⟩ := pair
    obtain ⟨key,x,won⟩ := recorded_image_origin _ _ _ _ (bound w mem) img
    have publication := won
    obtain ⟨_,_,_,_,_,cand,_⟩ := publication
    obtain ⟨p,m,_,sent,reply,_,id,_,size,_,_,xkey,_⟩ := candidate_receipt _ _ _ cand
    refine ⟨w,mem,x,out.row,g.headers,v,m,p,name,name ▸ version,?_,won,xkey.symm.trans key,
      fileEq,sent,reply,fileEq ▸ id,size⟩
    cases route with
    | key => exact ModelListing.key_header_from_storeAt parse inferenceBase ⟨inferenceBase,ref⟩ stores g granted
    | account =>
      obtain ⟨t,_,read,_,_,_,_,_,issuer,headers⟩ :=
        ModelListing.account_header_from_storeAt parse inferenceBase ⟨inferenceBase,ref⟩ stores g granted
      exact ⟨t,read,issuer,headers⟩

/-- Only credential scopes encountered in this deployment need to be distinct
    for distinct headers. No global injectivity of SHA-256 is asserted. -/
theorem wire_post_credentials (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (ref : String) (s : Authorization.Stores) (digest : String → String) (versions : String → Option String)
    (workers : List RecordedWorker) (attachment file : String) (bound : ∀ w ∈ workers, Bound w.table)
    (separated : ∀ w ∈ workers, ∀ x row, Published digest w.history x row →
      ∀ h, selectedHeaders route s ref h →
        (stockKey digest x.headers "").scope = (stockKey digest h "").scope → x.headers = h)
    (wire : pickFile (recordedResult (Inference.stockGrant route parse ref s).outcome digest versions)
      workers attachment = some file) :
    ∃ w ∈ workers, ∃ x row p m normalized, Published digest w.history x row ∧ row.file = file ∧
      versions attachment = some x.variant ∧ selectedHeaders route s ref x.headers ∧
      FilesTransport.prepare x.headers (.upload x.upload) = some p ∧
      FilesTransport.normalized x.headers = some normalized ∧ p.headers = FilesTransport.headerObject normalized ∧
      p.url = "https://api.deepseek.com/anthropic/v1/files" ∧ p.httpMethod = "POST" ∧ p.redirect = "error" ∧
      x.reply = some m ∧ m.id = some file ∧ m.size = some (x.upload.bytes.size : Int) := by
  obtain ⟨w,wm,x,row,h,v,m,p,_,version,auth,won,key,fileEq,sent,reply,id,size⟩ :=
    wire_accepted_post _ _ _ _ _ _ _ _ _ bound wire
  have scope := congrArg Key.scope key
  have headers := separated w wm x row won h auth scope
  have variant : x.variant = v := congrArg Key.variant key
  obtain ⟨rs,resource,rest⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨path,body⟩ := rs
  obtain ⟨normalized,nh,packet⟩ := Option.bind_eq_some_iff.mp rest
  simp at packet
  subst p
  obtain ⟨seconds,_,form⟩ := Option.bind_eq_some_iff.mp resource
  by_cases eligible : fileEligible x.upload.bytes.size seconds true = true
  · simp [eligible] at form
    obtain ⟨rfl,_⟩ := form
    exact ⟨w,wm,x,row,_,m,normalized,won,fileEq,variant ▸ version,headers ▸ auth,sent,nh,rfl,rfl,rfl,rfl,reply,id,size⟩
  · simp [eligible] at form

end HarnessSecurity.UploadIndex
