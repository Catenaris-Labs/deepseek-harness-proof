import { existsSync } from 'node:fs'
import { join } from 'node:path'
import { setTimeout } from 'node:timers/promises'
export const name = 'unit40-job'
export const inject = ['jobs']
export function apply(ctx) {
  const root = process.env.DSH_U40_GATES
  const controller = new AbortController()
  ctx.effect(() => () => controller.abort())
  async function gate(name) {
    while (!existsSync(join(root,name))) await setTimeout(10, undefined, { signal: controller.signal })
  }
  ctx.jobs.attachController('unit40')
  const jobId = ctx.jobs.start({
    label: 'Unit 40 reconnect', kind: 'bash',
    run(job) {
      const done = (async () => {
        job.append('头\n', {channel:'stdout'})
        await gate('burst')
        for (const [text,channel] of [['甲甲','stderr'],['乙乙','stdout'],['丙丙','stderr']]) job.append(text,{channel})
        process.send({type:'checkpoint',boundary:'burst-committed'})
        await gate('finish')
        job.append('Z',{channel:'stdout'})
        return { status:'completed' }
      })()
      return {done,cancel:() => controller.abort()}
    },
  })
  process.send({type:'checkpoint',boundary:jobId})
}
