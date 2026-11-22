export const name = 'unit34-declared-barrier'
export const inject = ['sessions', 'tools']

export async function apply(ctx) {
  if (process.env.DSH_UNIT34_PARK !== '1') return
  const { NativeToolExecutor } = await import(process.env.DSH_NATIVE_EXECUTOR)
  ctx.on('agent/pre-step', async ({ agent, turn, step }, next) => {
    if (turn === 1 && step === 2) {
      const native = new NativeToolExecutor(agent.ctx)
      agent.ctx.tools.setExecutor({
        describe: definitions => native.describe(definitions),
        async execute(input) {
          const [call] = input.calls
          if (input.calls.length === 1 && call.id === 'u34-reused' && call.name === 'unit32_probe' &&
              JSON.parse(call.arguments).label === 'ARG_FRESH') {
            // The agent has appended assistant/message. Native batch settlement has not begun.
            await ctx.sessions.flush(agent.session)
            process.send({ type: 'checkpoint', boundary: 'declared-before-start', sessionId: agent.id })
            await new Promise(() => {})
          }
          return native.execute(input)
        },
      })
    }
    return next()
  })
}
