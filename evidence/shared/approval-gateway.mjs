import assert from 'node:assert/strict'
import { EventEmitter, on } from 'node:events'
import { Context } from '../../upstream/vendor/cordis/lib/index.js'
import Gateway from '../../upstream/packages/api/gateway/src/index.ts'
import { Peer } from '../../upstream/packages/client/connection/src/index.ts'
import { ownerPeer } from '../../upstream/packages/api/gateway/tests/peer.ts'

export function approvalGateway(keys) {
  const ctx = new Context()
  let resultRpc
  ctx.provide('connection', { rpc: { intercept(_channel, matches, handler) {
    assert.ok(matches('$events/result'))
    resultRpc = handler
    return async () => {}
  } } })
  const gateway = new Gateway(ctx, {})
  const peer = ownerPeer(ctx)
  const source = new EventEmitter()
  const unregister = gateway.registerRemoteEvents(async function* (signal) {
    try {
      for await (const [item] of on(source, 'request', { signal })) yield item
    } catch (error) {
      if (!signal.aborted) throw error
    }
  }, { home: '/fixture' })
  const decisions = new Map(keys.map(key => [key, []]))
  const subject = { ctx }
  function ask(call) {
    source.emit('request', {
      event: 'approval/request', request: { agent: subject, toolName: 'probe', callId: call },
      context: { value: ctx, subject, agentId: 'session' },
      resolve(outcome) { decisions.get(call).push(outcome.value) },
      reject(error) { decisions.get(call).push(String(error)) },
    })
  }
  return { ctx, gateway, peer, decisions, ask,
    // An empty capability probe does not identify or answer an event.
    probeAnswerAccess: (reader, signal) => resultRpc('$events/result', {args:{}}, signal, reader),
    post: (payload, signal, actor = peer) => resultRpc('$events/result', { args: payload }, signal, actor),
    newOwner: interactions => new Peer(ctx, {principal: {kind: 'owner'}, interactions}),
    async close() { try { await unregister() } finally { await ctx.fiber.dispose() } },
  }
}
