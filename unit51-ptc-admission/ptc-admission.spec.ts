import { execFileSync } from 'node:child_process'
import { mkdtemp,realpath,rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { Context } from '@deepseek-ai/cordis'
import { SandboxUnavailableError } from '@deepseek-ai/dsh-sandbox'
import { expect,it,vi } from 'vitest'
import { mountRuntime } from '../setup.ts'

const unit=process.env.DSH_U51_DIR!
function judge(mode: string, output: object, reason?: string) {
  const binary = join(unit, 'lean/.lake/build/bin/unit51-judge')
  const reply = execFileSync(binary, {encoding: 'utf8', input: JSON.stringify({id: 1, input: mode, output}) + '\n'})
  expect(JSON.parse(reply), JSON.stringify(output)).toMatchObject(reason ? {verdict: 'reject', reason} : {verdict: 'accept'})
}

it.skipIf(process.platform!=='darwin').each(['unavailable','one','two'])('bounds normal worker and binding admissions (%s)',async mode=>{
  const world=await realpath(await mkdtemp(join(tmpdir(),'u51-')))
  const ctx=new Context()
  const heapMb=mode==='two'?128:64
  const {runtime}=await mountRuntime(ctx,{maxPendingCalls:mode==='one'?1:2,maxOldGenerationSizeMb:heapMb,timeoutMs:5000},
    {mode:'workspace-write',workspaceRoot:world})
  const confine=vi.spyOn(ctx.sandbox,'confine')
  if(mode==='unavailable')confine.mockImplementation(async (_argv,p)=>{throw new SandboxUnavailableError(p.mode,'unit51 unavailable')})
  const spawns=vi.spyOn(ctx.subprocess,'spawn')
  const calls:string[]=[]
  const release=Promise.withResolvers<null>()
  try {
    const bindings=[{global:'tools',functions:{mark:async (value:unknown)=>{
      calls.push(String(value))
      return value==='first'?release.promise:null
    }}}]
    const pending=runtime.run(runtime.resolve({cwd:world,bindings,
      program:'return await Promise.all([tools.mark("first"),tools.mark("second")]);'}))
    if(mode==='two') {
      await expect.poll(()=>calls.length).toBe(2)
      release.resolve(null)
    } else if(mode==='one') {
      // Give the worker's two immediately-issued calls time to reach the bounded dispatcher.
      // Wait for the actual result/worker shutdown signal, then release the accepted local work.
      await expect.poll(()=>calls.length).toBe(1)
      await expect.poll(async()=>spawns.mock.results[0]?.value?.done.then(()=>true),{timeout:7500}).toBe(true)
      release.resolve(null)
    }
    const result=await pending
    expect(confine).toHaveBeenCalledOnce()
    const argv=confine.mock.calls[0][0]
    expect(argv).toContain('--max-old-space-size='+heapMb)
    if(mode!=='unavailable'){
      const actual=spawns.mock.calls[0][0].argv
      expect(actual).toContain('--max-old-space-size='+heapMb)
      expect(actual[0]).toMatch(/sandbox-exec$/u)
    }
    if(mode==='one')expect(result.error?.message).toContain('pending binding calls exceed')
    const trace={spawns:spawns.mock.calls.length,calls,outcome:result.error?.kind??'success'}
    judge(mode, trace)
    judge(mode, {...trace,spawns:3},'worker admission')
    judge(mode, {...trace,calls:[...calls,'extra']},'binding admission')
    judge(mode, {...trace,outcome:'pending'},'settlement')
  } finally {
    release.resolve(null)
    spawns.mockRestore()
    confine.mockRestore()
    await rm(world,{recursive:true,force:true})
  }
},15000)

it.skipIf(process.platform !== 'darwin').each(['exact-bytes', 'over-bytes', 'released-bytes'])(
  'bounds aggregate UTF-8 binding bytes (%s)', async mode => {
    const world = await realpath(await mkdtemp(join(tmpdir(), 'u51-wire-')))
    const ctx = new Context()
    const held = Promise.withResolvers<null>()
    try {
      const {runtime} = await mountRuntime(ctx, {maxPendingCalls: 4, maxMessageBytes: 4096, timeoutMs: 5000},
        {mode: 'workspace-write', workspaceRoot: world})
      const spawns = vi.spyOn(ctx.subprocess, 'spawn')
      const first = '甲'.repeat(680)
      const suffix = mode === 'exact-bytes' ? 'xx' : 'xxx'
      const second = '乙'.repeat(682) + suffix
      const wireBytes = [first, second].map(text => Buffer.byteLength(JSON.stringify([text])))
      const calls: string[] = []
      const bindings = [{global: 'tools', functions: {mark: async (value: unknown) => {
        expect([first, second]).toContain(value)
        calls.push(value === first ? 'first' : 'second')
        return value === first ? held.promise : null
      }}}]
      const dispatchedTogether = mode !== 'released-bytes'
      const program = 'const a = "甲".repeat(680), b = "乙".repeat(682) + ' + JSON.stringify(suffix) + ';'
        + (dispatchedTogether ? 'await Promise.all([tools.mark(a), tools.mark(b)])' : 'await tools.mark(a); await tools.mark(b)')
      const pending = runtime.run(runtime.resolve({cwd: world, bindings, program}))
      await expect.poll(() => calls.length).toBeGreaterThan(0)
      if (mode === 'exact-bytes') await expect.poll(() => calls.length).toBe(2)
      if (mode === 'over-bytes') {
        await expect.poll(async () => spawns.mock.results[0]?.value?.done.then(() => true), {timeout: 7500}).toBe(true)
      }
      held.resolve(null)
      const result = await pending
      if (mode === 'over-bytes') expect(result.error?.message).toContain('pending binding calls exceed')
      expect(spawns.mock.calls[0][0].argv[0]).toMatch(/sandbox-exec$/u)
      const trace = {spawns: spawns.mock.calls.length, calls, outcome: result.error?.kind ?? 'success', wireBytes}
      judge(mode, trace)
      judge(mode, {...trace, wireBytes: [first.length, second.length]}, 'wire sizes')
      judge(mode, {...trace, calls: []}, 'binding admission')
      judge(mode, {...trace, outcome: 'pending'}, 'settlement')
    } finally {
      held.resolve(null)
      await ctx.fiber.dispose()
      await rm(world, {recursive: true, force: true})
    }
  }, 15000,
)
