// The inputs here are already settled child epochs. The Web suite covers the
// preceding tool dispatch and the subsequent delivery to the parent provider.
import { finalAssistantOutput } from '../../../upstream/packages/subagent/subagent/src/assistant-output.ts'
import { epochStopReason } from '../../../upstream/packages/subagent/subagent/src/lifecycle.ts'
import { createSettlementMessage } from '../../../upstream/packages/subagent/subagent/src/continuation-messages.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

function observe(ops) {
  const notices = []
  return ops.map(({ sender, callId, text, failed }) => {
    const block = value => [{ type: 'text', text: value }]
    // A tool error can still be reported by a successfully settled child's
    // closing assistant message, as in the mixed-outcome Web scenario.
    const journal = [
      { type: 'tool/result', seq: 0, data: { turn: 1, step: 1, message: { toolCallId: callId, isError: failed, content: block(text) } } },
      { type: 'assistant/message', seq: 1, surfaceOp: 'append', data: { turn: 1, step: 2, stream: [], message: { content: block(text) } } },
      { type: 'turn/end', seq: 2, data: { turn: 1, reason: { kind: 'completed' } } },
    ]
    const terminal = { stopReason: epochStopReason(journal), output: finalAssistantOutput(journal) ?? [] }
    const notice = createSettlementMessage(sender, sender, terminal)
    const values = notice.content.filter(p => p.type === 'text' && p.text.startsWith('VALUE_'))
    if (values.length !== 1) throw Error('missing or repeated closing value')
    notices.push({ sender: notice.source.senderSessionId, value: values[0].text })
    return [...notices]
  })
}
const inputs = []
for (const labels of [['A', 'B'], ['B', 'A'], ['A', 'B', 'A']]) for (const shared of [true, false]) {
  for (const firstError of [true, false]) inputs.push(labels.map((sender, i) => ({
    sender, callId: shared ? 'shared' : 'call-' + i, failed: i === 0 && firstError, text: 'VALUE_' + sender + '_' + i,
  })))
}
await compareInputs(new URL('../../../lean/properties/agents/unit28-sibling-agents/.lake/build/bin/unit28-judge', import.meta.url), '--notices', inputs, observe)
