import { randomUUID } from 'node:crypto'

export const name = 'claim-crash-probe'
export const inject = ['agents', 'sessions']

export function apply(ctx) {
  const mode = process.env.DSH_CLAIM_CRASH
  if (!mode) return
  const go = Promise.withResolvers()
  const onMessage = message => { if (message?.type === 'release-claim') go.resolve() }
  process.on('message', onMessage)
  ctx.effect(() => () => process.off('message', onMessage), 'claim crash checkpoint')
  let stepMessage, turnMessage
  ctx.on('agent/inbox/inserted', ({agent, message}) => {
    if (turnMessage || !message.content.some(b => b.text === 'CLAIM_TURN')) return
    turnMessage = message
    stepMessage = { ...message, id: randomUUID(), source: { ...message.source, rpcId: randomUUID() },
      content: [{ type: 'text', text: 'CLAIM_STEP' }] }
    agent.inject(stepMessage)
  })
  ctx.on('agent/request', async ({agent}, next) => {
    if (!turnMessage || !stepMessage) return next()
    // Ensure an open step and both claims really predate the cancellation on disk.
    await ctx.sessions.flush(agent.session)
    process.send({ type: 'checkpoint', boundary: 'claimed', sessionId: agent.id })
    await go.promise
    agent.stopPreservingInput()
    if (mode === 'discard') {
      await agent.cancel({ kind: 'user' }, { keepInbox: false })
      // Kill immediately at the production acknowledgement, with no test-side flush.
      process.kill(process.pid, 'SIGKILL')
      return new Promise(() => {})
    }
    const splice = agent.inbox.splice.bind(agent.inbox)
    agent.inbox.splice = (lane, start, remove, inserted) => {
      if (lane === 'next-turn' && inserted.some(m => m.id === turnMessage.id)) {
        // Both restores normally run in one JS stack. Cut execution before the
        // second write and let the real backend flush the first committed splice.
        void ctx.sessions.flush(agent.session).then(() => process.kill(process.pid, 'SIGKILL'))
        throw new Error('test cut before the second lane restore')
      }
      return splice(lane, start, remove, inserted)
    }
    return next()
  }, { prepend: true })
}
