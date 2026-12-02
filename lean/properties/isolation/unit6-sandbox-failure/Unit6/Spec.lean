import Unit6.Proofs

/-! The rules of `spec/isolation/unit6-sandbox-failure.md` as theorems about the model.

`step mode` is one event of a Bash command under a sandbox mode; `settle` is a command
whose sandbox fails. The original `2e39e70` and the fork `254a15c` agree on this unit: its
comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit6.Spec

/-- S1: in a confined mode the raw command is never spawned, the command runs only inside a
started runner, and a sandbox fault never runs it. -/
theorem s1_no_raw (mode : SandboxMode) (events : List CommandEvent) (confined : mode ≠ .dangerFullAccess) :
    (∀ state ∈ replay mode {} events, .raw ∉ state.spawns) ∧
      (∀ state ∈ replay mode {} events, state.commandRan = true → state.runnerStarted = true) :=
  ⟨restricted_trace_no_raw mode events confined, restricted_trace_requires_runner mode events confined⟩

theorem s1_fault (mode : SandboxMode) (fault : Failure) (events : List CommandEvent) (confined : mode ≠ .dangerFullAccess) :
    (∀ state ∈ replay mode (settle mode fault) events, state.commandRan = false) :=
  restricted_fault_stays_closed mode fault events confined

/-- S2: a sandbox fault ends the command `unavailable`, and an ended command stays as it
ended. -/
theorem s2_reported (mode : SandboxMode) (fault : Failure) (confined : mode ≠ .dangerFullAccess) :
    (settle mode fault).phase = .ended .unavailable ∧ (settle mode fault).commandRan = false :=
  restricted_fault_never_runs mode fault confined

theorem s2_terminal (mode : SandboxMode) (s : SandboxState) (outcome : CommandOutcome) (events : List CommandEvent)
    (ended : s.phase = .ended outcome) : ∀ state ∈ replay mode s events, state = s :=
  terminal_trace_unchanged mode s outcome events ended

/-- S3: with `danger-full-access` the same command runs raw, without the sandbox. -/
theorem s3_control (fault : Failure) :
    (settle .dangerFullAccess fault).consultedSandbox = false ∧ (settle .dangerFullAccess fault).spawns = [.raw] ∧
      (settle .dangerFullAccess fault).commandRan = true := full_access_control fault

end Unit6.Spec
