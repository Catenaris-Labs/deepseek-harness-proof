import Unit46.Proofs

/-! The rules of `spec/turns/unit46-stop-crash-redelivery.md` as theorems about the model.

`step` advances one request through delivery, stop, drain, crash and reconnects. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit46.Spec

/-- D1: a request is admitted at most once, however often it is redelivered. -/
theorem d1_once (s : RedeliveryState) (h : s.admissions ≤ 1) (events : List RedeliveryInput) :
    (events.foldl step s).admissions ≤ 1 :=
  admission_bound (s := s) (h := h) (events := events)

theorem d1_redelivery (s : RedeliveryState) (h : s.phase ≠ .fresh) : step s .deliver = s :=
  redelivery_noop (s := s) (h := h)


/-- D2: a disconnect and reconnect change nothing. -/
theorem d2_carrier (s : RedeliveryState) : step (step s .disconnect) .reconnect = s :=
  carrier_independent (s := s)


/-- D3, D4: a crash before the drain ends interrupted, after it aborted; the ending survives
every later event, so nothing reruns. -/
theorem d3_interrupted :
    ([.deliver,.stop,.crash,.drain,.deliver] : List RedeliveryInput).foldl step {} = ⟨.interrupted,1⟩ :=
  crash_before_drain 

theorem d3_aborted :
    ([.deliver,.stop,.drain,.crash,.deliver] : List RedeliveryInput).foldl step {} = ⟨.aborted,1⟩ :=
  cancelled_before_crash 

theorem d4_terminal (s : RedeliveryState) (events : List RedeliveryInput)
    (terminal : s.phase = .aborted ∨ s.phase = .interrupted) :
    events.foldl step s = s :=
  terminal_settlement_survives_every_suffix (s := s) (events := events) (terminal := terminal)


end Unit46.Spec
