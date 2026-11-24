import { approvalGateway } from '../../shared/approval-gateway.mjs'
import assert from 'node:assert/strict'
import { setImmediate as drain } from 'node:timers/promises'
import { PendingApproval } from '../../../upstream/packages/client/ui-approval/src/client/contract/slots.ts'
import { compareTrace } from '../../shared/compare-predictions.mjs'

const binary = new URL('../../../lean/properties/approval/unit9-web-approval/.lake/build/bin/unit9-judge', import.meta.url)

async function exercise(ops, checkpoint) {
  const { gateway, peer, decisions, ask, post, close } = approvalGateway(['a', 'b'])
  const originalIds = new Map()
  let client
  async function connect() {
    const stop = new AbortController()
    const stream = await gateway.wireStream.open('$events', { args: {} }, (async function* () {})(), peer, stop.signal)
    const iterator = stream[Symbol.asyncIterator]()
    const { value: ready } = await iterator.next()
    assert.equal(ready.type, 'ready')
    const cards = new Map()
    const reader = (async () => {
      for await (const frame of iterator) {
        assert.equal(frame.type, 'waterfall')
        assert.equal(frame.event, 'approval/request')
        assert.equal(frame.agentId, 'session')
        const call = frame.request.callId
        assert.ok(decisions.has(call), 'delivery for an unknown call')
        assert.ok(!cards.has(call), 'duplicate delivery in one connection generation')
        if (originalIds.has(call)) assert.equal(frame.eventId, originalIds.get(call), 'replay changed event ID')
        originalIds.set(call, frame.eventId)
        const card = new PendingApproval(frame.agentId, { ...frame.request, signal: stop.signal })
        card.result.catch(() => {})
        cards.set(call, { card, eventId: frame.eventId })
      }
    })()
    client = { stop, cards, reader, id: ready.clientId }
  }
  async function disconnect() {
    client.stop.abort()
    await client.reader
  }
  try {
    await connect()
    for (const op of ops) {
      const call = op.at(-1).toLowerCase()
      if (op.startsWith('ask')) {
        ask(call)
      } else if (op === 'down') await disconnect()
      else if (op === 'up') await connect()
      else {
        const { card, eventId } = client.cards.get(call)
        const answer = card.answer(op.startsWith('allow') ? 'allowed-once' : 'rejected')
        if (client.stop.signal.aborted) {
          await assert.rejects(answer, /settled/)
        } else {
          await answer
          const reply = await post({ clientId: client.id, eventId,
            outcome: { kind: 'result', value: await card.result } }, client.stop.signal)
          assert.equal(reply.ok, true)
        }
      }
      // In-process adapter: all queued deliveries complete in microtasks.
      await drain()
      checkpoint(op, { online: gateway.hasLiveClient(), pending: gateway.getPendingRemoteEvents().length,
        answerable: ['a', 'b'].map(k => client.cards.get(k)?.card.answerable ?? false),
        decisions: [...decisions.values()] })
    }
  } finally {
    try { if (client) await disconnect() } finally { await close() }
  }
}

let sequences = 0
let steps = 0
for (const asks of [['askA', 'askB'], ['askB', 'askA']]) {
  for (const first of ['A', 'B']) {
    for (const left of ['allow', 'deny']) for (const right of ['allow', 'deny']) {
      const actions = [...asks, left + first, right + (first === 'A' ? 'B' : 'A')]
      // Drop and reconnect on either side of each request/answer. Requests may
      // arrive offline, but a user can answer only a currently delivered card.
      const plans = [actions, [...asks, 'down', left + first, 'up', ...actions.slice(2)]]
      for (let down = 0; down <= actions.length; down++) {
        for (let up = down; up <= actions.length && (up === down || up <= 2); up++) {
          plans.push([...actions.slice(0, down), 'down', ...actions.slice(down, up), 'up', ...actions.slice(up)])
        }
      }
      for (const plan of plans) {
        await compareTrace(binary, plan, check => exercise(plan, check))
        sequences++
        steps += plan.length
      }
    }
  }
}
console.log('Unit 9:', sequences, 'sequences,', steps, 'steps matched')
