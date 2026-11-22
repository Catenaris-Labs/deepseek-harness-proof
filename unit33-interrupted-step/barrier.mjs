export const name = 'unit33-result-barrier'
export const inject = ['sessions']

export function apply(ctx) {
  ctx.on('tools/execute', async (exec, next) => {
    const result = await next()
    if (process.env.DSH_UNIT33_PARK === '1' && exec.name === 'unit32_probe' &&
        exec.arguments?.label === 'ARG_FRESH' && !result.isError && result.value === 'RESULT_FRESH') {
      await ctx.sessions.flush(exec.agent.session)
      process.send({ type: 'checkpoint', boundary: 'returned-RESULT_FRESH', sessionId: exec.agent.id })
      await new Promise(() => {})
    }
    return result
  }, { prepend: true })
}
