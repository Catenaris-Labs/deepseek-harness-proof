import { appendFile } from 'node:fs/promises'

export const name = 'unit32-probe'
export const inject = ['tools']
export function apply(ctx) {
  ctx.tools.register({
    name: 'unit32_probe',
    description: 'Run a deterministic local recovery probe.',
    parameters: { type: 'object', properties: { label: { type: 'string' } }, required: ['label'] },
    output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
    async execute({ label }, exec) {
      await appendFile(process.env.DSH_UNIT32_EFFECTS, JSON.stringify([process.pid, exec.callId, label]) + '\n')
      switch (label) {
        case 'ARG_ALPHA': return 'RESULT_ALPHA'
        case 'ARG_BETA': throw new Error('RESULT_BETA')
        case 'ARG_FRESH': return 'RESULT_FRESH'
        default: throw new Error('Unexpected fixture argument')
      }
    },
  })
}
