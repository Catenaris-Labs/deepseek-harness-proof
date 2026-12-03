import SettingsView
import EventFeed

namespace HarnessSecurity.SettingsNotice
open Lean Pure SettingsView EventFeed

def event (n : String × Nat) : Notification := ⟨settingsEventName,#[toJson n.1,toJson n.2],[]⟩

def publish (c : Client) (a : Access) (o : Output) :=
  o.notice.bind fun n => publication c a (event n)

theorem delivered_notice_exact (c : Client) (a : Access) (o : Output) (packet : Json) :
    publish c a o = some packet ↔ ∃ n, o.notice = some n ∧ packet = wire (event n) ∧
      (c.answers = true ∨ a.kindNow = "owner" ∨
       (a.available = true ∧ Remote.permittedAt a.permissions "event:settings/document-updated" 0 Remote.global)) := by
  simp only [publish,Option.bind_eq_some_iff,publication_iff,event,Resolution.notificationResources,
    List.isEmpty_nil,↓reduceIte,Option.some.injEq,exists_eq_left',settingsEventName]
  constructor <;> rintro ⟨n,hn,hp,grant⟩ <;> refine ⟨n,hn,hp,?_⟩
  · rcases grant with g|g|⟨ok,all⟩
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr ⟨ok,all 0 _ rfl⟩)
  · rcases grant with g|g|⟨ok,allowed⟩
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · refine Or.inr (Or.inr ⟨ok,?_⟩)
      intro i r atIndex
      cases i <;> simp_all

def deliveries (c : Client) (access : List Access) (observations : List Output) :=
  (access.zip observations).filterMap (fun (a,o) => publish c a o)

theorem subscriber_history_preserved (f : String → String) (inj : Function.Injective f)
    (c : Client) (access : List Access) (m : Option Memory) (reads : List (Option Frame)) :
    deliveries c access (history (m.map (changeMemo f)) (reads.map (Option.map (changeFrame f)))) =
      deliveries c access (history m reads) := by rw [complete_read_history f inj]

theorem write_subscriber_history_preserved (f : String → String) (inj : Function.Injective f)
    (c : Client) (access : List Access) (m : Option Memory) (reads : List (Option String × Option Frame)) :
    deliveries c access (writeReads (m.map (changeMemo f)) (reads.map (fun (ns,s) => (ns,s.map (changeFrame f))))) =
      deliveries c access (writeReads m reads) := by rw [all_write_reads_substitution f inj]

end HarnessSecurity.SettingsNotice
