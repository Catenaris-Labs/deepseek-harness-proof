// Observe one durable cut through the production inbox and recovery closer.
// Both targets run the identical append/claim schedule from a new journal.
import { journalInbox } from './record-inbox-recovery.mjs'
import { openTurnClosers } from '../../upstream/packages/core/session/src/repair.ts'

// All order-preserving interleavings of the two independent journal prefixes.
function* interleave(xs, ys) {
  if (!xs.length || !ys.length) { yield [...xs, ...ys]; return }
  for (const tail of interleave(xs.slice(1), ys)) yield [xs[0], ...tail]
  for (const tail of interleave(xs, ys.slice(1))) yield [ys[0], ...tail]
}
function* schedules() {
  const seen = new Set()
  for (const tool of [['declare', 'start', 'ask', 'answer'], ['declare', 'ask', 'answer', 'start']]) {
    for (const queue of [[], ['submit'], ['submit', 'claim'], ['submit', 'claim', 'recordUser']]) {
      for (let prefix = 0; prefix <= tool.length; prefix++) {
        for (const events of interleave(queue, tool.slice(0, prefix))) {
          const key = events.join(',')
          if (seen.has(key)) continue
          seen.add(key)
          for (const cold of [1, 2, 3]) yield [...events, ...Array(cold).fill('restart')]
        }
      }
    }
  }
}
for (const atStep of [false, true]) for (const steps of schedules()) {
  const { events, session, inbox } = journalInbox()
  const prompt = { id: 'm', role: 'user', source: { kind: 'user', rpcId: 'rpc' },
    content: [{ type: 'text', text: 'queued' }] }
  const target = atStep ? 'next-step' : 'next-turn'
  const frames = []
  for (const op of steps) {
    if (op === 'submit') inbox.append(target, prompt)
    if (op === 'claim') inbox.claim('next-turn', 1)
    if (op === 'recordUser') session.append('user/message', prompt)
    if (op === 'declare') session.append('assistant/message', { turn: 1, step: 1,
      message: { role: 'assistant', content: [{ type: 'tool-call', id: 'c', name: 'probe', arguments: '{}' }] } })
    if (op === 'start') session.append('tool/call', { turn: 1, step: 1, callId: 'c', name: 'probe', arguments: '{}' })
    if (op === 'ask') session.append('approval/asked', { id: 'q', callId: 'c', toolName: 'probe' })
    if (op === 'answer') session.append('approval/decided', { id: 'q', outcome: 'allowed-once' })
    if (op === 'restart') for (const e of openTurnClosers(events, { kind: 'interrupted' })) session.append(e.type, e.data)
    frames.push({ stepQueue: inbox.nextStep.map(m => m.id), turnQueue: inbox.nextTurn.map(m => m.id),
      decisions: events.flatMap(e => e.type === 'approval/decided' ? [[e.data.id, e.data.outcome]] : []),
      results: events.flatMap(e => e.type === 'tool/result' ? [[e.data.message.toolCallId, e.data.error.code]] : []) })
  }
  console.log(JSON.stringify({ input: { steps, atStep }, output: { steps: frames } }))
}
