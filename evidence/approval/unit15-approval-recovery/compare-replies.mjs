import assert from 'node:assert/strict'
import { setImmediate as drain } from 'node:timers/promises'
import { approvalGateway } from '../../shared/approval-gateway.mjs'
import { compareTrace } from '../../shared/compare-predictions.mjs'

const keys = ['first', 'second']
const windows = ['left', 'right']
const binary = new URL('../../../lean/properties/approval/unit15-approval-recovery/.lake/build/bin/unit15-judge', import.meta.url)

async function exercise(ops, check) {
  const { gateway, peer, ask, decisions, post, close } = approvalGateway(keys)
  const clients = new Map()
  const envelopes = new Map()
  const identities = new Map()
  async function disconnect(window) {
    const client = clients.get(window)
    if (!client) return
    client.stop.abort()
    await client.reader
    clients.delete(window)
  }
  async function connect(window) {
    const stop = new AbortController()
    const stream = await gateway.wireStream.open('$events', { args: {} }, (async function* () {})(), peer, stop.signal)
    const iterator = stream[Symbol.asyncIterator]()
    const { value: ready } = await iterator.next()
    assert.equal(ready.type, 'ready')
    const visible = new Map()
    const reader = (async () => {
      for await (const frame of iterator) {
        if (frame.type === 'cancel') {
          const key = keys.find(key => visible.get(key) === frame.eventId)
          assert.ok(key, 'withdrawal must refer to a delivered event')
          visible.delete(key)
        } else {
          assert.equal(frame.event, 'approval/request')
          const key = frame.request.callId
          assert.ok(keys.includes(key) && !visible.has(key))
          if (identities.has(key)) assert.equal(identities.get(key), frame.eventId)
          identities.set(key, frame.eventId)
          visible.set(key, frame.eventId)
        }
      }
    })()
    clients.set(window, { id: ready.clientId, stop, reader, visible })
  }
  try {
    keys.forEach(ask)
    await drain()
    for (const op of ops) {
      const { cmd, window, slot, choice } = op
      const client = clients.get(window)
      let receipt = null
      if (cmd === 'connect') await connect(window)
      else if (cmd === 'disconnect') await disconnect(window)
      else if (cmd === 'save') {
        const eventId = client.visible.get(slot)
        assert.ok(eventId, 'window must have received the event before preparing its reply')
        envelopes.set(window, { clientId: client.id, eventId,
          outcome: { kind: 'result', value: choice === 'allow' ? 'allowed-once' : 'rejected' } })
      } else {
        const envelope = envelopes.get(window)
        const reply = await post(envelope, new AbortController().signal)
        receipt = reply.ok ? 'ok' : reply.error.code
        if (reply.ok && client?.id === envelope.clientId) {
          const key = keys.find(key => client.visible.get(key) === envelope.eventId)
          if (key) client.visible.delete(key) // sender accepted; other windows get a withdrawal frame
        }
      }
      await drain()
      check(op, { receipt, decisions: [...decisions.values()], pending: gateway.getPendingRemoteEvents().length,
        visible: windows.map(w => keys.map(k => clients.get(w)?.visible.has(k) ?? false)) })
    }
  } finally {
    try { for (const window of windows) await disconnect(window) } finally { await close() }
  }
}

const connect = window => ({ cmd: 'connect', window })
const disconnect = window => ({ cmd: 'disconnect', window })
const deliver = window => ({ cmd: 'deliver', window })
const save = (window, slot, choice) => ({ cmd: 'save', window, slot, choice })
const plans = []
for (const winner of windows) for (const first of keys) for (const choice of ['allow', 'deny']) {
  const other = windows.find(w => w !== winner)
  const second = keys.find(k => k !== first)
  const contrary = choice === 'allow' ? 'deny' : 'allow'
  const prefix = [connect(winner), connect(other), save(winner, first, choice), save(other, first, contrary)]
  const refresh = [disconnect(other), connect(other)]
  for (const timing of ['live', 'beforeWinner', 'afterWinner']) {
    plans.push([...prefix, ...(timing === 'beforeWinner' ? refresh : []), deliver(winner),
      ...(timing === 'afterWinner' ? refresh : []), deliver(other), deliver(winner),
      save(other, second, contrary), deliver(other)])
  }
  // Retry the captured reply on a retired generation while its event is still pending.
  plans.push([...prefix, ...refresh, deliver(other), save(other, first, contrary), deliver(other),
    deliver(winner), save(winner, second, choice), deliver(winner)])
}
for (const plan of plans) await compareTrace(binary, plan, check => exercise(plan, check))
console.log('Unit 15:', plans.length, 'sequences,', plans.reduce((n, plan) => n + plan.length, 0), 'steps matched')
