import { execFile } from 'node:child_process'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { promisify } from 'node:util'
import { Context } from '@deepseek-ai/cordis'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import { createUserMessage } from '@deepseek-ai/dsh-llm'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { SessionId } from '@deepseek-ai/dsh-session'
import { expect,it } from 'vitest'
import { MockAdapter, textResponse, toolCallResponse } from '../mock-adapter.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const unit = process.env.DSH_U43_DIR!
// Observe one stop schedule against a real independent process. Nothing here consults the model.
async function observe({ mode }: { mode: string }) {
  const world = await mkdtemp(join(tmpdir(),'u43-'))
  const effects = join(world,'effects'), release = join(world,'release')
  const ctx = new Context()
  try {
    await writeFile(effects,'')
    await mountAgentLoopTestDependencies(ctx)
    await ctx.plugin(AgentLoop,{agents:[]})
    const adapter = new MockAdapter([toolCallResponse('u43-one','unit43_writer',{}),textResponse('done')])
    ctx.effect(() => ctx.llm.registerAdapter(['mock'],adapter))
    let signal:AbortSignal | undefined
    ctx.tools.register({name:'unit43_writer',description:'Write two harmless local markers',parameters:{type:'object',properties:{}},
      output:{schema:{type:'string'},render:(_args,value) => [{type:'text',text:value}]},
      async execute(_args,exec) {
        signal = exec.signal
        // The external operation deliberately has no AbortSignal contract.
        await promisify(execFile)(process.execPath,[join(unit,'writer.mjs'),world],{timeout:16000})
        return 'U43_RETURNED'
      }})
    const agent = await ctx.agentLoop.create(brandString<SessionId>('u43-'+mode),{provider:'mock',model:'mock'})
    agent.followup(createUserMessage({source:{kind:'user'},content:[{type:'text',text:'U43_TASK'}]}))
    await expect.poll(() => readFile(effects,'utf8')).toBe('before\n')
    const frames: unknown[] = []
    async function checkpoint() {
      const log = agent.session.snapshotEvents()
      frames.push({
        aborted: signal?.aborted,
        writes: (await readFile(effects, 'utf8')).trimEnd().split('\n'),
        codes: log.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code ?? 'success'] : []),
        ends: log.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : []),
      })
    }
    await checkpoint()
    if (mode === 'stop') { agent.cancel({kind:'user'}); await checkpoint() }
    await writeFile(release,'continue')
    await expect.poll(() => readFile(effects,'utf8')).toBe('before\nafter\n')
    await checkpoint()
    if (mode === 'stop-after-write') { agent.cancel({kind:'user'}); await checkpoint() }
    const midway = agent.session.snapshotEvents()
    const pendingEnds = midway.filter(e => e.type === 'turn/end').length
    const pendingResults = midway.filter(e => e.type === 'tool/result').length
    const abortedMidway = signal?.aborted ?? null
    await writeFile(join(world, 'exit'),'finish')
    await agent.whenIdle()
    await checkpoint()
    agent.cancel({kind:'user'})
    await checkpoint()
    const events = agent.session.snapshotEvents()
    const starts = events.filter(e => e.type === 'tool/call')
    const results = events.filter(e => e.type === 'tool/result')
    const ends = events.filter(e => e.type === 'turn/end')
    return { frames, abortedMidway, pendingEnds, pendingResults, starts: starts.length, results: results.map(r => ({
      linked: JSON.stringify(r.sourceEventSeqs) === JSON.stringify(starts.map(s => s.seq)), callId: r.data.message.toolCallId,
      isError: Boolean(r.data.message.isError), returned: JSON.stringify(r.data.message.content).includes('U43_RETURNED'),
      code: r.data.error?.code ?? 'success' })), ends: ends.map(e => e.data.reason.kind),
      external: (await readFile(effects,'utf8')).trim().split('\n'), requests: adapter.requests.length }
  } finally {
    try { await Promise.all([release,join(world,'exit')].map(path => writeFile(path,'cleanup'))); await ctx.fiber.dispose() } finally { await rm(world,{recursive:true,force:true}) }
  }
}

const modes = ['stop', 'stop-after-write', 'finish'].map(mode => ({ mode }))
const inputs = (requestedInputs() as typeof modes | undefined) ?? modes
it.each(inputs)('drains an actual independent process ($mode)', input =>
  compareInputs(pathToFileURL(join(unit, '../../../lean/properties/turns/unit43-external-stop/.lake/build/bin/unit43-judge')),
    '--observe', [input], observe), 22_000)
