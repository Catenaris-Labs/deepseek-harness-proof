import Model.RetiredCall

namespace Model

def networkForward (s : SessionState) (k : CardOccurrence) (socket : SocketEndpoint String) (path : String) :=
  sessionStep s (.service (.connect k socket path))

/-- Joint admission for a live invocation, the restricted runner, the socket
    allowlist and the proxy resource. A successful attempt adds one destination. -/
theorem forwarded_iff (s : SessionState) (k : CardOccurrence) (socket : SocketEndpoint String) (path : String)
    (target : SocketEndpoint String) :
    (networkForward s k socket path).services.forwarded = s.services.forwarded ++ [(k,target)] ↔
      liveOccurrence s k = true ∧ s.services.launch k = .command ∧
      permitsEndpoint s.services.ports socket.address true socket.port = true ∧
      ∃ r, s.services.route = some r ∧ socket = r.proxy ∧ path = r.resource ∧ target = r.destination := by
  cases live : liveOccurrence s k <;> by_cases stage : s.services.launch k = .command <;>
    cases port : permitsEndpoint s.services.ports socket.address true socket.port <;>
    simp [networkForward,sessionStep,serviceStep,live,stage,port]
  cases route : s.services.route with
  | none => simp
  | some r =>
    by_cases sock : socket = r.proxy <;> by_cases resource : path = r.resource <;>
      simp [proxyDestination,sock,resource,eq_comm]

theorem closed_cannot_forward (s : SessionState) (k : CardOccurrence) (socket : SocketEndpoint String) (path : String)
    (closed : liveOccurrence s k = false) :
    (networkForward s k socket path).services.forwarded = s.services.forwarded := by
  simp [networkForward,sessionStep,serviceStep,closed]

theorem sibling_session_unchanged (h : SessionId → SessionState) (watch : SessionId)
    (events : List RoutedOp) (apart : ∀ e ∈ events, e.session ≠ watch) :
    (hostJournal.runFrom h events) watch = h watch := by
  induction events generalizing h with
  | nil => rfl
  | cons e es ih =>
    have ne := Ne.symm (apart e (by simp))
    exact (ih (hostJournal.step h e) (fun x hx => apart x (by simp [hx]))).trans (by simp [hostJournal,putAt,ne])

/-- Follow a successful open through replacement and revocation. The old
    handle still serves the admitted bytes, a fresh request is denied, and
    after regrant the old URL redirects to the replacement's digest. -/
theorem revoke_and_replace (s : SessionState) (peer path : String) (handle slot cap : Nat)
    (old fresh : List UInt8) (digest : List UInt8 → String)
    (entry : s.services.manifest[slot]? = some ⟨.localDisk,path⟩)
    (stored : s.services.files ⟨.localDisk,path⟩ = some old) (reader : s.services.readers peer = true)
    (oldFits : old.length ≤ cap) (newFits : fresh.length ≤ cap) (changed : digest old ≠ digest fresh) :
    let ref : FileRef := ⟨.localDisk,path⟩
    let url := some (digest old)
    let next := sessionMachine.runFrom s [.service (.openFile (.viewer peer) slot handle cap url digest),
      .service (.store ref (some fresh)),.service (.grant peer false)]
    let regranted := sessionStep next (.service (.grant peer true))
    next.services.transfers handle = some ⟨ref,old⟩ ∧
      openDelivery next.services (.viewer peer) slot cap url digest = .forbidden ∧
      openDelivery regranted.services (.viewer peer) slot cap url digest = .redirect (digest fresh) := by
  simp [sessionMachine,Smh.Machine.runFrom,sessionStep,serviceStep,openDelivery,sourceBytes,putAt,
    reader,entry,stored,Nat.not_lt_of_ge oldFits,Nat.not_lt_of_ge newFits,changed]

theorem restart_preserves_manifest_drops_handles (s : SessionState) (handle : Nat) :
    (sessionStep s .restart).services.manifest = s.services.manifest ∧
    (sessionStep s .restart).services.transfers handle = none := ⟨rfl,rfl⟩

theorem opened_bytes_come_from_manifest (s : Services) (reader : Reader) (slot cap : Nat)
    (version : Option String) (digest : List UInt8 → String) (d : Download)
    (ok : openDelivery s reader slot cap version digest = .content d) :
    s.manifest[slot]? = some d.source ∧ sourceBytes s d.source = some d.bytes ∧
    d.bytes.length ≤ cap ∧ version = some (digest d.bytes) := by
  cases reader <;> simp [openDelivery] at ok <;>
    repeat' first | split at ok | contradiction | (simp_all; done)
  all_goals injection ok with eq; subst d; exact ⟨by assumption, by assumption, by dsimp; omega, by assumption⟩

theorem write_changes_require_approved_runner (s : SessionState) (k : CardOccurrence) (ask : ApprovalId)
    (root path : String) (bytes : List UInt8)
    (changed : (sessionStep s (.commandWrite k ask root path bytes)).services.files (commandFile root path) ≠
      s.services.files (commandFile root path)) :
    liveOccurrence s k = true ∧ s.services.launch k = .command ∧
      s.asks ask = some ⟨k,some .allowed⟩ ∧ root ∈ s.services.rootsAtLaunch k := by
  by_cases ok : permittedWrite s k ask root path
  · simp [permittedWrite] at ok
    exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2⟩
  · simp [sessionStep,ok] at changed

/-- The restricted command captures the grant at launch. Revocation afterwards
    preserves that command's policy. A later download checks the reader again. -/
theorem approved_write_then_download (k : CardOccurrence) (q : ApprovalId) (bytes : List UInt8)
    (digest : List UInt8 → String) (path : String)
    (valid : ∀ part ∈ path.splitOn "/", (part ≠ "" ∧ part ≠ ".") ∧ part ≠ "..") :
    let ref := commandFile "workspace" path
    let run := sessionMachine.run [.declare k ⟨"write","{}"⟩,.ask k q,.answer q .allowed,
      .service (.pathGrant 1 "workspace" true),.service (.launch k .begin),
      .service (.pathGrant 1 "workspace" false),.service (.launch k .prepared),.service (.launch k .started),
      .commandWrite k q "workspace" path bytes,.service (.publish ref),
      .service (.openFile .owner 0 1 bytes.length (some (digest bytes)) digest)]
    run.services.transfers 1 = some ⟨ref,bytes⟩ := by
  simp [sessionMachine,Smh.Machine.run,Smh.Machine.runFrom,sessionStep,serviceStep,liveOccurrence,
    permittedWrite,commandFile,insertRun,putAt,launchStages,openDelivery,sourceBytes]
  simp only [ite_eq_left valid]
  simp [putAt]

/-- Quantify over all intervening Host operations, including grants, reconfiguration,
    sibling turns and new calls reusing the public ID. A retired occurrence
    cannot issue another confined file write or proxy forward. -/
theorem retired_suffix_has_no_command_effect (host : SessionId → SessionState) (sid : SessionId)
    (k : CardOccurrence) (q : ApprovalId) (row : RunSlot)
    (pending : (host sid).asks q = some ⟨k,none⟩) (seen : (host sid).runs k = some row)
    (active : row.phase = .running) (openCall : row.result = none) (suffix : List RoutedOp)
    (id : ApprovalId) (root path : String) (bytes : List UInt8) (socket : SocketEndpoint String) :
    let s := (hostJournal.runFrom host (⟨sid,.stop k⟩ :: suffix)) sid
    (networkForward s k socket path).services.forwarded = s.services.forwarded ∧
      (sessionStep s (.commandWrite k id root path bytes)).services = s.services := by
  obtain ⟨_,r,present,ended,_⟩ := stopped_occurrence_survives_reuse host sid k q row pending seen active openCall suffix
  let s := (hostJournal.runFrom host (⟨sid,.stop k⟩ :: suffix)) sid
  change s.runs k = some r at present
  have closed : liveOccurrence s k = false := by simp [liveOccurrence,present,ended]
  refine ⟨closed_cannot_forward s k socket path closed,?_⟩
  change (sessionStep s (.commandWrite k id root path bytes)).services = s.services
  simp [sessionStep,permittedWrite,closed]

end Model
