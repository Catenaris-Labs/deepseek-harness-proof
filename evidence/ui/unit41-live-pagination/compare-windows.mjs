// A real chat assembler receives an opening, an older page and live arrivals.
// Repeated text has distinct sequence and message IDs throughout.
import { ConversationNodeAssembler } from '../../../upstream/packages/client/ui-conversation/src/client/conversation/assembler.ts'
import { messageDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/message.ts'
import { unknownFallbackDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/fallback.ts'
import { chatViewDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/chat-snapshot-builder.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

function entries(page) {
  return page.values.map((text, i) => {
    const seq = page.first + i
    return {
      type: 'event', event: {
        seq, time: seq, type: 'user/message', surfaceOp: 'append',
        data: { role: 'user', id: 'message-' + seq, source: { kind: 'user' }, content: [{ type: 'text', text }] }
      }
    }
  })
}
function observe(plan, redelivery = false) {
  const a = new ConversationNodeAssembler({ entries: () => [messageDefinition], fallbackEntry: () => unknownFallbackDefinition },
    { entries: () => [chatViewDefinition] })
  function view() {
    a.flush()
    const snapshot = a.snapshot('chat')
    return snapshot.order.flatMap(key => {
      const { messageId, content } = snapshot.nodes.get(key).data
      return content.map(c => redelivery ? [messageId, c.text] : c.text)
    })
  }
  a.replaceWindow(entries(plan.opening), true)
  a.activateTarget('chat')
  const checkpoints = [view()]
  const history = () => a.prepend(entries(plan.history), false)
  const live = () => entries(plan.arrival).forEach(entry => a.append(entry))
  const actions = plan.liveFirst ? [live, history] : [history, live]
  if (redelivery) actions.splice(plan.liveFirst ? 2 : 1, 0, history)
  if (redelivery) actions.push(history)
  for (const action of actions) {
    action()
    checkpoints.push(view())
  }
  return checkpoints
}
const inputs = []
for (const old of [1, 2, 3]) for (const tail of [1, 2, 3]) for (const delta of [1, 2, 3]) {
  for (const liveFirst of [true, false]) for (const repeat of [true, false]) {
    const page = (first, n) => ({ first, values: Array.from({ length: n }, (_, i) => repeat ? 'same' : 'text-' + (first + i)) })
    inputs.push({ opening: page(old, tail), history: page(0, old), arrival: page(old + tail, delta), liveFirst })
  }
}
await compareInputs(new URL('../../../lean/properties/ui/unit41-live-pagination/.lake/build/bin/unit41-judge', import.meta.url), '--windows', inputs, observe)
await compareInputs(new URL('../../../lean/properties/ui/unit41-live-pagination/.lake/build/bin/unit41-judge', import.meta.url), '--redelivery', inputs, plan => observe(plan, true))
