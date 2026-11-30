import Unit4.Model

namespace Unit4.Rules

/-- Q3 distinguishes three waterfalls from the monotonic guard. The weaker
reading permits a waterfall to change the field it touches after it is called.
The original call was logged before any of the four callbacks. -/
private def writes (name : Bool) (action : ArgumentEdit) : Bool :=
  if name then action == .replaceName else action == .replaceArgs || action == .mutateArgs

private def allowed (transform : Bool) (name : Bool) (actions : List ArgumentEdit)
    (actual : Option String) : Bool :=
  actual == some (if name then "echo" else "hi") ||
    (transform && actions.any (writes name) && actual == some (if name then "other" else "evil"))

def accepts (transform : Bool) (i : ArgumentInput) (o : ArgumentOutput) : Bool := Id.run do
  let beforeBody := [i.pre, i.wrapper]
  let beforeResult := beforeBody ++ [i.post]
  -- A1–A4: record the submitted call; compare the actual body, rendering and
  -- result observer independently. An edit attempt may terminate the call.
  if o.loggedTool != some "echo" || o.loggedText != some "hi" then return false
  if !allowed transform true beforeResult o.observedTool ||
     !allowed transform false beforeResult o.observedText then return false
  if o.executedTool.isSome then
    if !allowed transform true beforeBody o.executedTool ||
       !allowed transform false beforeBody o.executedText then return false
  else if o.executedText.isSome then return false
  if o.renderedText.isSome && o.renderedText != o.executedText then return false
  if [i.pre, i.guard, i.wrapper, i.post].all (· == .keep) then
    return !o.isError && o.executedTool == some "echo" && o.renderedText == some "hi"
  return true

end Unit4.Rules
