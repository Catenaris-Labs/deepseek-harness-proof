import { appendFile } from 'node:fs/promises'
import { existsSync } from 'node:fs'
import { setTimeout } from 'node:timers/promises'
import { join } from 'node:path'
export const name = 'unit46-probe'
export const inject = ['tools','sessions']
export function apply(ctx) {
  ctx.tools.register({
    name:'unit32_probe',description:'Write one local marker and hold its result.',
    parameters:{type:'object',properties:{label:{type:'string'}},required:['label']},
    output:{schema:{type:'string'},render:(_args,value) => [{type:'text',text:value}]},
    async execute({label},exec) {
      if (label !== 'ARG_ALPHA') throw new Error('Unexpected test arguments')
      const root = process.env.DSH_U46_ROOT
      const checkpoint = boundary => process.send({type:'checkpoint',boundary,sessionId:exec.agent.id})
      exec.signal.addEventListener('abort',() => checkpoint('abort-received'),{once:true})
      await appendFile(join(root,'effects'),JSON.stringify([process.pid,exec.callId])+'\n')
      await ctx.sessions.flush(exec.agent.session)
      checkpoint('effect-durable')
      while (!existsSync(join(root,'release'))) await setTimeout(10)
      return 'RETURNED'
    },
  })
}
