import WebPresetAuthority
import WebDefaultAgent
import PiRestoredDispatch

namespace HarnessSecurity.P1Inventory

/-- Registration sites are full preset paths, not package names: subagent and
    subagent-fork use the same package. The inventory includes indirect providers. -/
def standardSites (windows profile : Bool) :=
  ((WebPresetRows.rows.filter fun r => r.preset == WebDefaultAgent.preset &&
    r.guards.all (WebPresetAuthority.enabled windows profile)).map WebPresetRows.Row.path)

def expectedSites (windows profile : Bool) : List (List String) :=
  [["persona"],["agent-instructions"],["time-context"],[if windows then "tool-pwsh" else "tool-bash"],
   ["tool-fs"],["tool-fs-search"],["tool-jobs"],["tool-schedule"],["skill-filesystem"],["tool-skill"],
   ["command-goal"],["tool-goal"],["planning","plan-mode"],["compaction","compaction-basic"],
   ["compaction","command-compact"],["compaction","tool-result-pruner"],
   ["delegation","tool-subagent-control"],["delegation","tool-subagent"],["delegation","tool-subagent-fork"],
   ["delegation","workflow-ptc"],["delegation","tool-workflow"],["tool-ask-user"],["tool-todo"],["tool-web"],
   ["tool-cordis"],["present"],["tool-office"]] ++ (if profile then [["tool-plugin-manager"]] else [])

theorem standard_registration_sites (windows profile : Bool) :
    standardSites windows profile = expectedSites windows profile := by
  cases windows <;> cases profile <;> decide

/-- Static definitions, active startup names and extension factories are three
    separate inventories; dynamically registered tools have no static name bound. -/
theorem pi_surfaces :
    PiToolDefaults.requested = ["read","bash","edit","write"] ∧
    PiRestoredDispatch.providers.map PiRestoredDispatch.Provider.name =
      ["read","bash","powershell","edit","write","grep","find","ls","codemode","tool_search"] ∧
    PiBundledSurface.extensions = ["llama.cpp","codemode","tool-search","mcp"] := by decide

end HarnessSecurity.P1Inventory
