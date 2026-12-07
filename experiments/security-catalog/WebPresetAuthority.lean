import WebPresetRows
import ScheduleReads
import ScheduleTargets

namespace HarnessSecurity.WebPresetAuthority
open WebPresetRows ScheduleAuthority

def enabled (windows profileContext : Bool) : Guard → Bool
  | .never => false
  | .posix => !windows
  | .windows => windows
  | .profileContext => profileContext

def providers (preset : String) (windows profileContext : Bool) : List String :=
  (rows.filter fun r => r.preset == preset && r.guards.all (enabled windows profileContext)).map Row.provider

theorem provider_iff (preset provider : String) (windows profileContext : Bool) :
    provider ∈ providers preset windows profileContext ↔
      ∃ r ∈ rows, r.preset = preset ∧ (∀ g ∈ r.guards, enabled windows profileContext g = true) ∧
        r.provider = provider := by
  simp [providers, List.mem_map, List.mem_filter, List.all_eq_true]
  grind

def scheduleProvider := "@deepseek-ai/dsh-tool-schedule"

theorem schedule_presets (preset : String) (windows profileContext : Bool) (stock : preset ∈ presetIds) :
    scheduleProvider ∈ providers preset windows profileContext ↔
      preset = "standard" ∨ preset = "ptc" ∨ preset = "cordis" := by
  simp [presetIds] at stock
  rcases stock with rfl | rfl | rfl | rfl <;> cases windows <;> cases profileContext <;> decide

/-- Applied to a read from a declared preset Schedule provider. The same
    deployed row covers both platforms and does not require a profile context. -/
theorem ordinary_schedule (preset : String) (windows profileContext : Bool) (stock : preset ∈ presetIds)
    (installedRow : scheduleProvider ∈ providers preset windows profileContext)
    (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call) (i : Nat)
    (g : String) (q : Approval.Question) (st : Approval.Stages) (f : Frame)
    (opened : Bool) (op : ScheduleReads.Read)
    (namePreserved : ∀ c, calls[i]? = some c → c.name = f.name)
    (hit : (fromBatch preset actor scope native ptc calls i g q st f).bind (ScheduleReads.atTable opened) = some op) :
    (preset = "standard" ∨ preset = "cordis") ∧
      ∃ c, calls[i]? = some c ∧ c.name = ScheduleSource.toolName f.args.operation ∧
        ScheduleReads.read g q st f opened = some op := by
  obtain ⟨_, nativePreset, origin⟩ := ScheduleReads.model_batch_read _ _ _ _ _ _ _ _ _ _ _ _ _ namePreserved hit
  have eligible := (schedule_presets _ _ _ stock).mp installedRow
  exact ⟨by grind, origin⟩

end HarnessSecurity.WebPresetAuthority
