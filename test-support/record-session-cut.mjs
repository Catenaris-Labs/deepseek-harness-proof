// Observe one durable cut through the production inbox and recovery closer.
// Both targets run the identical append/claim schedule from a new journal.
import { journalInbox } from './record-inbox-recovery.mjs'
import { openTurnClosers } from '../upstream/packages/core/session/src/repair.ts'

for (const atStep of [false, true]) for (const claimed of [false, true]) for (const allow of [false, true]) {
  const { events, session, inbox } = journalInbox()
  const prompt = { id: 'm', role: 'user', source: { kind: 'user', rpcId: 'rpc' },
    content: [{ type: 'text', text: 'queued' }] }
  const target = atStep ? 'next-step' : 'next-turn'
  const steps = ['submit', ...(claimed ? ['claim'] : []), 'declare', 'start', 'ask', ...(allow ? ['answer'] : []),
    'restart', 'restart']
  const frames = []
  for (const op of steps) {
    if (op === 'submit') inbox.append(target, prompt)
    if (op === 'claim') inbox.claim('next-turn', 1)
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
