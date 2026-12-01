import { mkdtemp,realpath,rm } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { SandboxUnavailableError } from '@deepseek-ai/dsh-sandbox'
import { expect,it,vi } from 'vitest'
import { ProgramWorker } from '../../src/worker.ts'
import { mountRuntime } from '../setup.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const unit=process.env.DSH_U51_DIR!
// Each observer reports what the runtime did; nothing here consults the model.
async function admission(mode: string) {
  const world=await realpath(await mkdtemp(join(tmpdir(),'u51-')))
  const ctx=new Context()
  const heapMb=mode==='two'?128:64
  const limits = {maxPendingCalls: mode === 'one' ? 1 : 2, maxMessageBytes: 134_217_728}
  const {runtime}=await mountRuntime(ctx,{...limits,maxOldGenerationSizeMb:heapMb,timeoutMs:5000},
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
    const heap='--max-old-space-size='+heapMb
    const actual=spawns.mock.calls[0]?.[0].argv
    return { confines: confine.mock.calls.length, confinedHeap: !!confine.mock.calls[0]?.[0].includes(heap),
      spawnedHeap: actual ? actual.includes(heap) : null, sandboxExec: actual ? /sandbox-exec$/u.test(actual[0]) : null,
      limitReported: !!result.error?.message.includes('pending binding calls exceed'),
      spawns: spawns.mock.calls.length, accepted: calls.map(v => ['first','second'].indexOf(v)), outcome: result.error?.kind ?? 'success' }
  } finally {
    release.resolve(null)
    spawns.mockRestore()
    confine.mockRestore()
    await rm(world,{recursive:true,force:true})
  }
}

async function bytes(mode: string) {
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
        calls.push(value === first ? 'first' : value === second ? 'second' : 'other')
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
      return { limitReported: !!result.error?.message.includes('pending binding calls exceed'),
        sandboxExec: /sandbox-exec$/u.test(spawns.mock.calls[0]?.[0].argv[0] ?? ''), spawns: spawns.mock.calls.length,
        accepted: calls.map(v => ['first','second'].indexOf(v)), outcome: result.error?.kind ?? 'success', wireBytes }
    } finally {
      held.resolve(null)
      await ctx.fiber.dispose()
      await rm(world, {recursive: true, force: true})
    }
}

async function overlap(first: number) {
  const labels = ['alpha','长一点','third']
  const second = 1 - first
  const ops = [{enter:{id:0}}, {enter:{id:1}}, {resolve:{id:2}}, {resolve:{id:first}}, {resolve:{id:first}},
    {resolve:{id:second}}, {enter:{id:2}}, {resolve:{id:2}}]
  const ctx = new Context()
  const world = await realpath(await mkdtemp(join(tmpdir(),'u51-counts-')))
  const gates = labels.map(() => Promise.withResolvers<null>())
  const entered = labels.map(() => Promise.withResolvers<void>())
  const active = new Set<number>()
  const samples: object[] = []
  const run = vi.spyOn(ProgramWorker.prototype,'run')
  function sample() {
    // The read-only probe reads counters maintained by the production dispatcher.
    const worker = run.mock.contexts.at(-1) as unknown as {active?:{pending:number;pendingBytes:number}}
    samples.push({pending: worker.active?.pending ?? 0, bytes:worker.active?.pendingBytes ?? 0, labels:[...active].sort()})
  }
  try {
    const {runtime} = await mountRuntime(ctx,{maxPendingCalls:2,maxMessageBytes:4096,timeoutMs:8000},
      {mode:'workspace-write',workspaceRoot:world})
    const bindings = [{global:'tools',functions:{hold:async (arg:unknown) => {
      const id = labels.indexOf(String(arg))
      active.add(id)
      sample()
      entered[id].resolve()
      try { await gates[id].promise; return arg } finally { active.delete(id) }
    }}}]
    const pending = runtime.run(runtime.resolve({bindings,cwd:world,
      program:'return await Promise.all([tools.hold("alpha"),tools.hold("长一点")]);'}))
    await entered[second].promise
    await entered[first].promise
    // This promise is the third producer's real return value once it is admitted.
    // Completing it early cannot release either of the worker's pending reservations.
    gates[2].resolve(null)
    await new Promise<void>(resolve => setImmediate(resolve))
    sample()
    gates[first].resolve(null)
    await expect.poll(() => (run.mock.contexts.at(-1) as unknown as {active:{pending:number}}).active.pending).toBe(1)
    sample()
    gates[first].resolve(null)
    await new Promise<void>(ok => setImmediate(ok))
    sample()
    // End the batch before admitting an independent third call.
    gates[second].resolve(null)
    const pair = await pending
    sample()
    const next = runtime.run(runtime.resolve({bindings,cwd:world,program:'return await tools.hold("third");'}))
    await entered[2].promise
    gates[2].resolve(null)
    const result = await next
    sample()
    void ops
    return { samples, pair: { error: pair.error?.kind ?? null, value: pair.value ?? null },
      next: { error: result.error?.kind ?? null, value: result.value ?? null } }
  } finally {
    for (const gate of gates) gate.resolve(null)
    run.mockRestore()
    await ctx.fiber.dispose()
    await rm(world,{recursive:true,force:true})
  }
}

type Case = { group: 'admission' | 'bytes'; mode: string } | { group: 'overlap'; first: number }
const cases: Case[] = [
  ...['unavailable', 'one', 'two'].map(mode => ({ group: 'admission' as const, mode })),
  ...['exact-bytes', 'over-bytes', 'released-bytes'].map(mode => ({ group: 'bytes' as const, mode })),
  ...[0, 1].map(first => ({ group: 'overlap' as const, first })),
]
const inputs = (requestedInputs() as Case[] | undefined) ?? cases
it.skipIf(process.platform !== 'darwin').each(inputs)('bounds PTC admissions ($group)', input =>
  compareInputs(pathToFileURL(join(unit, '../../../lean/properties/isolation/unit51-ptc-admission/.lake/build/bin/unit51-judge')),
    '--observe', [input], (c: Case) => c.group === 'admission' ? admission(c.mode) : c.group === 'bytes' ? bytes(c.mode) : overlap(c.first)),
  15_000)
