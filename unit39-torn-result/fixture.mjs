import { existsSync } from 'node:fs'
import { readFile } from 'node:fs/promises'
import { setTimeout } from 'node:timers/promises'
import { join } from 'node:path'

export const name = 'unit39-checkpoints'
export const inject = ['sessions','approval']
export function apply(ctx) {
  async function waitFile(name) {
    const path = join(process.env.DSH_UNIT39_GATES, name)
    while (!existsSync(path)) await setTimeout(10)
    return readFile(path, 'utf8')
  }
  ctx.on('tools/pre-execute', async (exec, next) => exec.name === 'unit32_probe'
    ? { kind: 'ask', reason: 'Approve one local marker write' } : next(), { prepend: true })
  ctx.on('approval/request', async (req, next) => {
    if (req.toolName !== 'unit32_probe') return next()
    process.send({ type: 'checkpoint', boundary: req.callId + '-pending', sessionId: req.agent.id })
    const decision = await waitFile(req.callId)
    if (decision !== 'allowed-once' && decision !== 'rejected') throw new Error('Unexpected test decision')
    return decision
  }, { prepend: true })
  ctx.on('tools/execute', async (exec, next) => {
    const result = await next()
    if (exec.callId === 'u39-old' && result.value === 'RESULT_ALPHA') {
      await ctx.sessions.flush(exec.agent.session)
      process.send({ type: 'checkpoint', boundary: 'effect-returned', sessionId: exec.agent.id })
      await waitFile('release-result')
    }
    return result
  }, { prepend: true })
}
