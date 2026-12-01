import Unit33.Observe
import Unit34.Model

/-! The semantic model's prediction of the Web step-crash observation for the
`declared-before-start` cut, from the step-crash plan shared with unit 33 and this
unit's cards, which take each call's name and argument from its declaration. -/

open Lean

namespace Unit34

def observe := Unit33.observeFor 34 scriptedCards

end Unit34
