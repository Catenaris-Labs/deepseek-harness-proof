import PtyArgProgram
import PtyLaunch

namespace HarnessSecurity.PtyArgRefinement
open PtyArgSemantics PtyLaunchSource

theorem execution (env : Env) : run env program =
    if env.policy.mode = unrestricted then ([],.returned (env.exe :: env.args)) else
    match env.get "sandbox" with
    | none => ([.get "sandbox"],.threw "NO_SANDBOX")
    | some service =>
      ([.get "sandbox",.confine (env.exe :: env.args) env.policy env.signal],
        ((service (env.exe :: env.args) env.policy env.signal).map Outcome.returned).getD .hostFailed) := by
  cases env with
  | mk exe args policy signal get =>
    by_cases full : policy.mode = unrestricted <;> cases provider : get "sandbox" <;>
      simp [program,run,evalStmt,unrestricted] at full ⊢ <;> simp [full,provider]

theorem agrees_with_launch (env : Env) : (run env program).2.value =
    arguments env.policy env.exe env.args env.signal (env.get "sandbox") := by
  rw [execution]
  by_cases full : env.policy.mode = unrestricted
  · simp [full,arguments,Outcome.value]
  · cases provider : env.get "sandbox" with
    | none => simp [full,arguments,Outcome.value]
    | some service =>
      cases response : service (env.exe :: env.args) env.policy env.signal <;>
        simp [full,arguments,response,Outcome.value]

/-- Link the original branch sequence to the argv in an actual modeled PTY
    submission, at the same owner, session, policy fields and signal. -/
theorem issued_argv (h : PtyLaunch.Host) (actor : Nat) (f : PtyLaunch.Frame) (r : PtyLaunch.Request)
    (sent : PtyLaunch.launch h actor f = some r) :
    let env : Env := ⟨f.exe,f.args,h.policy (h.session actor),f.signal,
      fun name => if name = "sandbox" then h.confine else none⟩
    (run env program).2.value = some r.argv := by
  dsimp only
  rw [agrees_with_launch]
  obtain ⟨_,_,_,_,_,direct | restricted⟩ := PtyLaunch.effective_resource _ _ _ _ sent
  · simp [arguments,direct.1,direct.2]
  · obtain ⟨service,provider,result⟩ := restricted.2
    simpa [arguments,restricted.1,provider] using result

end HarnessSecurity.PtyArgRefinement
