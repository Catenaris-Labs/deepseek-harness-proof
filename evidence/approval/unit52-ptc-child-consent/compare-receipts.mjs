// Re-deliver only this owner's genuine receipts. The child gets its own event
// only after the owner has actually accepted the parent.
import assert from 'node:assert/strict'
import { approvalGateway } from '../../shared/approval-gateway.mjs'
import { compareInputs } from '../../shared/compare-predictions.mjs'

async function observe(ops) {
  const {gateway,peer,ask,decisions,post,close} = approvalGateway(['priorParent','retired','parent','child'])
  const stop = new AbortController()
  try {
    const stream = await gateway.wireStream.open('$events',{args:{}},(async function* () {})(),peer,stop.signal)
    const events = stream[Symbol.asyncIterator]()
    const ready = (await events.next()).value
    assert.equal(ready.type,'ready')
    const envelopes = new Map()
    async function issue(slot) {
      ask(slot)
      const frame = (await events.next()).value
      assert.equal(frame.request.callId,slot)
      envelopes.set(slot,{clientId:ready.clientId,eventId:frame.eventId})
    }
    if (ops.includes('retiredChild')) {
      for (const slot of ['priorParent','retired']) {
        await issue(slot)
        const reply = await post({...envelopes.get(slot),outcome:{kind:'result',value:'allowed-once'}},stop.signal)
        assert.ok(reply.ok)
        assert.deepEqual(decisions.get(slot), ['allowed-once'])
      }
    }
    await issue('parent')
    const rows = []
    for (const op of ops) {
      const parent = op.startsWith('parent')
      const slot = op === 'retiredChild' ? 'retired' : parent ? 'parent' : 'child'
      const envelope = envelopes.get(slot)
      assert.ok(envelope,'fixture can retry only an event it received')
      const choice = op === 'retiredChild' || op.endsWith('Allow')
      const before = decisions.get(slot).length
      const reply = await post({...envelope,outcome:{kind:'result',value:choice ? 'allowed-once' : 'rejected'}},stop.signal)
      const changed = decisions.get(slot).length !== before
      if (parent && changed && decisions.get(slot).at(-1) === 'allowed-once') await issue('child')
      rows.push({acknowledged:reply.ok,changed,pending:gateway.getPendingRemoteEvents().length,decisions:[...decisions].filter(([key]) => key === 'parent' || key === 'child').flatMap(([key,values]) => values.map(value => [key,value === 'allowed-once']))})
    }
    return rows
  } finally {stop.abort(); await close()}
}
const inputs = [
  ['retiredChild','parentAllow','retiredChild','childDeny','retiredChild'],
  ['retiredChild','parentAllow','retiredChild','childAllow'],
  ['retiredChild','parentDeny','retiredChild'],
  ['parentDeny','parentAllow'],['parentAllow','childDeny','childAllow'],
  ['parentAllow','parentAllow','childAllow','childDeny'],['parentAllow','childDeny','parentDeny','childDeny']]
await compareInputs(new URL('../../../lean/properties/approval/unit52-ptc-child-consent/.lake/build/bin/unit52-judge',import.meta.url),'--replySteps',inputs,observe)
