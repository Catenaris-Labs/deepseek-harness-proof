// In-process principals with one owned event. A reader can ask for interaction
// capability without ever seeing or supplying the owner's event identifier.
import assert from 'node:assert/strict'
import { peerFor } from '../../../upstream/packages/api/gateway/tests/peer.ts'
import { shareViewerPrincipal } from '../../../upstream/packages/experimental/liveshare/src/host/viewer-principal.ts'
import { approvalGateway } from '../../shared/approval-gateway.mjs'
import { compareInputs, words } from '../../shared/compare-predictions.mjs'

async function observe(ops) {
  const {ctx,gateway,peer,ask,decisions,post,probeAnswerAccess,close} = approvalGateway(['original'])
  const stop = new AbortController()
  const reader = peerFor(ctx,shareViewerPrincipal('fixture',{providerId:'fixture',tenantId:'test',subjectId:'reader'}))
  try {
    const stream = await gateway.wireStream.open('$events',{args:{}},(async function* () {})(),peer,stop.signal)
    const iterator = stream[Symbol.asyncIterator]()
    const ready = (await iterator.next()).value
    assert.equal(ready.type,'ready')
    ask('original')
    const frame = (await iterator.next()).value
    assert.equal(frame.request.callId,'original')
    const ownerChoice = {clientId:ready.clientId,eventId:frame.eventId,outcome:{kind:'result',value:'allowed-once'}}
    const rows = []
    for (const action of ops) {
      const before = decisions.get('original').length
      const reply = action === 'inspectReader' ? await probeAnswerAccess(reader,stop.signal) : await post(ownerChoice,stop.signal)
      const outcomes = [...decisions.get('original')]
      rows.push({receipt:reply.ok ? 'ok' : reply.error.code, pending:gateway.getPendingRemoteEvents().length,
        decisions:outcomes,changed:outcomes.length !== before})
    }
    return rows
  } finally {stop.abort(); await reader.dispose(); await close()}
}
await compareInputs(new URL('../../../lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge',import.meta.url),'--interaction',
  words(['inspectReader','approveOriginal'],3),observe)

// Only the in-memory fixture's owner scopes and its two inert callbacks exist here.
async function observePeers(ops) {
  const fixture = approvalGateway(['first', 'second'])
  const stop = new AbortController()
  const passive = fixture.newOwner('none')
  const other = fixture.newOwner('answer')
  try {
    const stream = await fixture.gateway.wireStream.open('$events', {args:{}}, (async function* () {})(), fixture.peer, stop.signal)
    const events = stream[Symbol.asyncIterator]()
    const ready = (await events.next()).value
    const receipts = new Map()
    for (const key of fixture.decisions.keys()) {
      fixture.ask(key)
      const frame = (await events.next()).value
      assert.equal(frame.request.callId, key)
      receipts.set(key, {clientId: ready.clientId, eventId: frame.eventId, outcome: {kind:'result', value:'allowed-once'}})
    }
    const rows = []
    for (const op of ops) {
      const reply = op === 'passive' ? await fixture.probeAnswerAccess(passive, stop.signal)
        : await fixture.post(receipts.get(op === 'second' ? 'second' : 'first'), stop.signal,
          op === 'otherPeer' ? other : fixture.peer)
      if (!reply.ok) assert.equal(reply.error.code, 'gateway/interactions-forbidden')
      rows.push({receipt: reply.ok, decisions: [...fixture.decisions.values()].map(values => [...values])})
    }
    return rows
  } finally { stop.abort(); await passive.dispose(); await other.dispose(); await fixture.close() }
}

await compareInputs(new URL('../../../lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge', import.meta.url), '--peer', [
  ['passive','otherPeer','second','first'], ['otherPeer','passive','first','second'],
  ['second','otherPeer','first','first'], ['first','passive','second','second'],
], observePeers)
