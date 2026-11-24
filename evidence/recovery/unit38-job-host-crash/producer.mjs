import { setTimeout as delay } from 'node:timers/promises'
import { appendFileSync, existsSync } from 'node:fs'

export const name = 'unit38-job-producer'
export const inject = ['tools','jobs']

export function apply(ctx) {
  let owned
  ctx.tools.register({
    name: 'unit38_start', description: 'Start one in-process recovery probe.', parameters: { type: 'object', properties: {} },
    output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
    async execute(_args, exec) {
      return ctx.jobs.start({
        owner: exec.agent.id, label: 'Unit 38 probe', kind: 'bash',
        toolCall: { callId: exec.callId, rootCallId: exec.rootCallId },
        run(job) {
          appendFileSync(process.env.DSH_U38_EFFECTS, JSON.stringify([process.pid, job.id]) + '\n')
          job.append('U38_SAVED\n', { channel: 'stdout' })
          const end = Promise.withResolvers()
          owned = { job, owner: exec.agent.id, end }
          return { done: end.promise, cancel: () => end.resolve({ status: 'killed' }) }
        },
      })
    },
  })
  ctx.on('session/event', (session, event) => {
    if (event.type !== 'turn/end' || session.id !== owned?.owner) return
    const { job, owner, end } = owned
    const status = ctx.jobs.get(job.id, owner).status
    job.append('U38_TAIL' + (process.env.DSH_U38_WIDE === 'yes' ? '.'.repeat(4096) : '') + '\n', { channel: 'stdout' })
    process.send({ type: 'checkpoint', sessionId: owner, boundary: status })
    if (process.env.DSH_U38_MODE === 'completed') {
      void (async () => {
        while (!existsSync(process.env.DSH_U38_COMPLETE)) await delay(10)
        end.resolve({ status: 'completed', detail: 'probe finished' })
      })()
    }
    owned = undefined
  })
}
