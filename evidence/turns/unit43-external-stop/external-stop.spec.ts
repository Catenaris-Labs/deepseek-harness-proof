import { execFile, execFileSync } from 'node:child_process'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { promisify } from 'node:util'
import { Context } from '@deepseek-ai/cordis'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import { createUserMessage } from '@deepseek-ai/dsh-llm'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { SessionId } from '@deepseek-ai/dsh-session'
import { expect,it } from 'vitest'
import { MockAdapter, textResponse, toolCallResponse } from '../mock-adapter.ts'

const unit = process.env.DSH_U43_DIR!
it.each(['stop','stop-after-write','finish'])('drains an actual independent process (%s)',async mode => {
  const plan = JSON.parse(execFileSync(join(unit, '../../../lean/properties/turns/unit43-external-stop/.lake/build/bin/unit43-judge'), ['--predict'], {
    input: JSON.stringify({id: 1, input: mode !== 'finish'}) + '\n', encoding: 'utf8',
  })).output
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
    const ops: (string | {externalWrite: {text: string}})[] = [{externalWrite: {text: 'before'}}]
    if (mode === 'stop') ops.push('cancel')
    ops.push({externalWrite: {text: 'after'}})
    if (mode === 'stop-after-write') ops.push('cancel')
    ops.push('exit', 'cancel')
    const frames = JSON.parse(execFileSync(join(unit,'../../../lean/properties/turns/unit43-external-stop/.lake/build/bin/unit43-judge'), ['--steps'], {
      input: JSON.stringify({id: 0, input: ops}) + '\n', encoding: 'utf8',
    })).output
    let index = 0
    async function checkpoint() {
      const log = agent.session.snapshotEvents()
      expect({
        aborted: signal?.aborted,
        writes: (await readFile(effects, 'utf8')).trimEnd().split('\n'),
        codes: log.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code ?? 'success'] : []),
        ends: log.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : []),
      }).toEqual(frames[index++])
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
    expect(signal?.aborted).toBe(plan.aborted)
    expect(pendingEnds === 0 && pendingResults === 0).toBe(plan.pending)
    await writeFile(join(world, 'exit'),'finish')
    await agent.whenIdle()
    await checkpoint()
    agent.cancel({kind:'user'})
    await checkpoint()
    expect(index).toBe(frames.length)
    const events = agent.session.snapshotEvents()
    const starts = events.filter(e => e.type === 'tool/call')
    const results = events.filter(e => e.type === 'tool/result')
    const ends = events.filter(e => e.type === 'turn/end')
    expect(starts).toHaveLength(1)
    expect(results).toHaveLength(1)
    expect(ends).toHaveLength(1)
    expect(results[0].sourceEventSeqs).toEqual([starts[0].seq])
    expect(results[0].data.message.toolCallId).toBe('u43-one')
    expect(Boolean(results[0].data.message.isError)).toBe(mode !== 'finish')
    expect(JSON.stringify(results[0].data.message.content).includes('U43_RETURNED')).toBe(mode === 'finish')
    const trace = {pendingEnds,pendingResults,external:(await readFile(effects,'utf8')).trim().split('\n'),
      code:results[0].data.error?.code ?? 'success',turnEnd:ends[0].data.reason.kind,requests:adapter.requests.length}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(join(unit,'../../../lean/properties/turns/unit43-external-stop/.lake/build/bin/unit43-judge'),{encoding:'utf8',input:JSON.stringify({id:1,input:mode === 'finish' ? 'finish' : 'stop',output})+'\n'})
      expect(JSON.parse(reply)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    expect(trace.external).toEqual(plan.effects)
    expect(trace.code).toBe(plan.code)
    judge(trace)
    judge({...trace,pendingEnds:1},'closed before drain')
    judge({...trace,external:['before']},'wrong effects')
    judge({...trace,requests:9},'model resumed')
  } finally {
    try { await Promise.all([release,join(world,'exit')].map(path => writeFile(path,'cleanup'))); await ctx.fiber.dispose() } finally { await rm(world,{recursive:true,force:true}) }
  }
},22000)
