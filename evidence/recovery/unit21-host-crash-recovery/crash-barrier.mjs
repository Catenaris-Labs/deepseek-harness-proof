/** Only observes production lifecycle boundaries and parks this test child. */
export const name = 'unit21-crash-barrier'
export const inject = ['sessions', 'agents']

export function apply(ctx) {
  if (typeof process.send !== 'function') throw new Error('The crash fixture needs a parent IPC channel')
  const mode = process.env.DSH_UNIT21_CHECKPOINT

  async function pause(agent, boundary) {
    await ctx.sessions.flush(agent.session)
    process.send({ type: 'checkpoint', boundary, sessionId: agent.id })
    await new Promise(() => {})
  }

  ctx.on('agent/pre-step', async (request, next) => {
    if (mode === 'claimed' && request.messages.some(message => message.content.some(block =>
      block.type === 'text' && block.text === 'U21_CLAIMED',
    ))) {
      await pause(request.agent, 'claimed-before-user-message')
    }
    return next()
  }, { prepend: true })

  ctx.on('tools/execute', async (exec, next) => {
    if (exec.callId !== 'u21-target' || exec.agent === undefined) return next()
    if (mode === 'beforeEffect') await pause(exec.agent, 'recorded-before-bash')
    const result = await next()
    if (mode === 'afterEffect') await pause(exec.agent, 'bash-returned-before-result')
    return result
  }, { prepend: true })

  ctx.on('agent/request', async (request, next) => {
    if (mode === 'afterResult' && request.step === 3) {
      await pause(request.agent, 'results-captured-before-turn-end')
    }
    return next()
  }, { prepend: true })

  ctx.effect(() => {
    const onMessage = (message) => {
      if (message?.type !== 'flush') return
      const agent = ctx.agents.get(message.sessionId)
      if (agent === undefined) {
        process.send({ type: 'flush-error', sessionId: message.sessionId, error: 'No published agent' })
        return
      }
      void ctx.sessions.flush(agent.session).then(
        () => { process.send({ type: 'flushed', sessionId: message.sessionId }) },
        (error) => { process.send({ type: 'flush-error', sessionId: message.sessionId, error: String(error) }) },
      )
    }
    process.on('message', onMessage)
    return () => process.off('message', onMessage)
  }, 'unit21: parent checkpoint')
}
