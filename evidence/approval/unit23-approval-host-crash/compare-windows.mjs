import assert from 'node:assert/strict'
import { approvalGateway } from '../../shared/approval-gateway.mjs'
import { compareInputs } from '../../shared/compare-predictions.mjs'

async function observe(ops) {
  const f = approvalGateway(['a','b'])
  let stop
  async function open(keys, issue) {
    stop = new AbortController()
    const stream = await f.gateway.wireStream.open('$events', {args:{}}, (async function* () {})(), f.peer, stop.signal)
    const iterator = stream[Symbol.asyncIterator]()
    const ready = (await iterator.next()).value
    assert.equal(ready.type, 'ready')
    const receipts = new Map()
    for (const key of keys) {
      if (issue) f.ask(key)
      const frame = (await iterator.next()).value
      assert.equal(frame.request.callId, key)
      receipts.set(key, {clientId:ready.clientId, eventId:frame.eventId, outcome:{kind:'result',value:'allowed-once'}})
    }
    return {iterator, receipts}
  }
  try {
    let client = await open(['a','b'], true)
    const saved = client.receipts.get('b')
    const rows = []
    for (const op of ops) {
      if (op === 'renew') {
        stop.abort()
        await client.iterator.return()
        client = await open(['b'], false)
        assert.equal(client.receipts.get('b').eventId, saved.eventId)
        assert.notEqual(client.receipts.get('b').clientId, saved.clientId)
      } else {
        const envelope = op === 'savedB' ? saved : client.receipts.get(op === 'allowA' ? 'a' : 'b')
        const result = await f.post(envelope, stop.signal)
        assert.equal(result.ok, op !== 'savedB' || envelope.clientId === client.receipts.get('b').clientId)
      }
      rows.push([...f.decisions.values()].map(values => {
        assert.ok(values.length <= 1)
        return values[0] === 'allowed-once'
      }))
    }
    return rows
  } finally { stop?.abort(); await f.close() }
}
await compareInputs(new URL('../../../lean/properties/approval/unit23-approval-host-crash/.lake/build/bin/unit23-judge', import.meta.url), '--windows', [
  ['allowA','renew','savedB','allowB'], ['allowA','allowA','renew','savedB','savedB','allowB'],
  ['allowA','renew','allowB','savedB'], ['savedB','allowA','allowB'],
], observe)
