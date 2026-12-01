import Unit26.Model

/-! The semantic model's prediction of the Web identity observation: `callPlan`'s rows
for the mode, with runtime handles numbered by first appearance. -/

open Lean

namespace Unit26

structure ObserveInput where
  mode : DispatchMode
  deriving FromJson

def observe (i : ObserveInput) : Json := Json.mkObj [("rows", toJson (callPlan i.mode))]

end Unit26
