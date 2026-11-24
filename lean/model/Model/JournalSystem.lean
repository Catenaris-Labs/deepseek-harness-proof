import Model.Session


namespace Model

/-- One legacy observation window fixes the occurrence and approval ID of each
    tracked invocation. Independent sessions may use the same IDs. Claims
    observe the inbox of one session, as in the single-queue system model. -/
structure JournalScope where
  keys : List InvocationKey
  inbox : SessionId
  occurrence : InvocationKey → CardOccurrence
  ticket : InvocationKey → ApprovalId
  publicId : ∀ k, (occurrence k).callId = k.callId
  uniqueTicket : ∀ i ∈ keys, ∀ j ∈ keys, i.sessionId = j.sessionId → ticket i = ticket j → i = j

def JournalScope.route (b : JournalScope) : SystemEvent → RoutedOp
  | .answer e => ⟨e.key.sessionId, .answer (b.ticket e.key) e.decision⟩
  | .stop k => ⟨k.sessionId, .stop (b.occurrence k)⟩
  | .finish k v => ⟨k.sessionId, .finish (b.occurrence k) v⟩
  | .claim t => ⟨b.inbox, .claim t⟩

def JournalScope.allowed (b : JournalScope) : SystemEvent → Prop
  | .answer e => e.key ∈ b.keys
  | .stop k | .finish k _ => k ∈ b.keys
  | .claim _ => True

abbrev JournalHost := SessionId → SessionState

def JournalScope.view (b : JournalScope) (h : JournalHost) : SystemState PromptIdentity where
  decisions k := if k ∈ b.keys then ((h k.sessionId).asks (b.ticket k)).bind ApprovalRecord.decision else none
  children k := if k ∈ b.keys then (((h k.sessionId).runs (b.occurrence k)).map RunSlot.phase).getD .running else .running
  waiting := (queuedAt (h b.inbox).prompts true, queuedAt (h b.inbox).prompts false)

end Model
