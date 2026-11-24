import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, readdir, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { model } from './unknown-result-provider.ts'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { compressZstdFrame, decompressZstdFrame, scanZstdFrames } from '../../../../packages/session/session-persistence-jsonl/src/zstd.ts'
import { authenticate, launchWebHost, type RealHost } from './web-host.ts'

const unit = process.env.DSH_UNIT39_DIR!
const wait = { timeout: 16000 }
async function plain(bytes: Buffer, encoding: string) {
  if (encoding === 'none') return bytes
  const scan = scanZstdFrames(bytes)
  expect(scan.tornStart).toBeUndefined()
  return Buffer.concat(await Promise.all(scan.frames.map(f => decompressZstdFrame(bytes.subarray(f.start, f.end)))))
}
function parse(bytes: Buffer): SessionEvent[] {
  expect(bytes.at(-1)).toBe(10)
  return bytes.toString().trimEnd().split('\n').slice(1).map(line => JSON.parse(line))
}
function outcome(rows: SessionEvent[]) {
  const found = rows.filter(e => e.type === 'tool/result' && e.data.message.toolCallId === 'u39-old')
  expect(found).toHaveLength(1)
  const r = found[0]
  expect(r.sourceEventSeqs).toHaveLength(1)
  if (r.data.message.isError) expect(r.data.error?.code).toBe('TOOL_OUTCOME_UNKNOWN')
  else expect(JSON.stringify(r.data.message.content)).toContain('RESULT_ALPHA')
  return { callId: r.data.message.toolCallId, source: r.sourceEventSeqs![0], outcome: r.data.message.isError ? 'unknown' : 'success' }
}

const cases = ['none','zstd'].flatMap(encoding => ['allow','deny','preserve'].map(mode => ({ encoding, mode })))
it.each(cases)('repairs a torn $encoding log and handles a later proposal ($mode)', async ({ encoding, mode }) => {
  const world = await realpath(await mkdtemp(join(tmpdir(), 'dsh-u39-')))
  const provider = await model()
  const hosts: RealHost[] = []
  try {
    const sessions = join(world,'sessions'), workspace = join(world,'workspace'), gates = join(world,'gates'), effects = join(world,'effects')
    await Promise.all([mkdir(workspace), mkdir(gates), writeFile(effects,''),
      copyFile(join(unit,'fixture.mjs'),join(world,'fixture.mjs')),
      copyFile(join(unit,'../unit32-call-restart/probe.mjs'),join(world,'probe.mjs')),
      copyFile(join(unit,'../unit21-host-crash-recovery/crash-barrier.mjs'),join(world,'flush.mjs'))])
    const overlay = join(world,'overlay.yml')
    await writeFile(overlay, `- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(sessions)}
    compression: ${encoding}
- id: session-title-llm
  disabled: true
- id: session-log-deepseek
  config:
    enabled: false
- insert:
    - id: unit39-fixture
      name: ./fixture.mjs
    - id: unit39-probe
      name: ./probe.mjs
    - id: unit39-flush
      name: ./flush.mjs
`)
    async function boot() {
      const host = launchWebHost(world, provider.url, overlay, { DSH_UNIT39_GATES: gates, DSH_UNIT32_EFFECTS: effects, DSH_UNIT21_CHECKPOINT: 'none' })
      hosts.push(host)
      return { host, rpc: await authenticate(await host.ready) }
    }
    const first = await boot()
    const { workspace: { workspaceId } } = await first.rpc<{workspace:{workspaceId:string}}>('workspace/create',{ path: workspace })
    const { sessionId } = await first.rpc<{sessionId:string}>('session/create',{ workspaceId })
    const prompt = (text: string) => ({ sessionId, requestId: randomUUID(), mode: 'queue', content: [{ type: 'text', text }] })
    const original = prompt('U39_ORIGINAL')
    async function markers(): Promise<[number,string,string][]> {
      return (await readFile(effects,'utf8')).trim().split('\n').filter(Boolean).map(line => JSON.parse(line))
    }
    async function checkpoint(host: RealHost, boundary: string) {
      await expect.poll(() => host.messages.some(m => m.type === 'checkpoint' && m.boundary === boundary && m.sessionId === sessionId),wait).toBe(true)
    }
    async function history(rpc: Awaited<ReturnType<typeof authenticate>>) {
      const log = await rpc<{records:{event:SessionEvent}[];hasMore:boolean}>('session/events',{ address:{ kind:'session',sessionId }, maxMessages:80 })
      expect(log.hasMore).toBe(false)
      return log.records.map(r => r.event)
    }
    const frames = JSON.parse(execFileSync(join(unit,'../../../lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge'), ['--lifecycle'], {
      input:JSON.stringify({id:1,input:mode})+'\n',encoding:'utf8',
    })).output
    let cursor = 0
    async function check(rows: SessionEvent[]) {
      expect({old:rows.flatMap(e => e.type === 'tool/result' && e.data.message.toolCallId === 'u39-old'
          ? [e.data.message.isError ? 'unknown' : 'success'] : []),
        asks:rows.flatMap(e => e.type === 'approval/asked' ? [e.data.callId] : []),
        decisions:rows.flatMap(e => e.type === 'approval/decided' ? [e.data.outcome] : []),
        effects:(await markers()).map(row => row[1])}).toEqual(frames[cursor++])
    }
    expect(await first.rpc('session/prompt', original)).toEqual({accepted:true})
    await checkpoint(first.host,'u39-old-pending')
    await check(await history(first.rpc))
    expect(await markers()).toEqual([])
    await writeFile(join(gates,'u39-old'),'allowed-once')
    await checkpoint(first.host,'effect-returned')
    const files = (await readdir(sessions,{recursive:true,withFileTypes:true})).filter(f => f.isFile() && f.name.endsWith(encoding === 'none' ? '.jsonl' : '.jsonl.zstd'))
    expect(files).toHaveLength(1)
    const path = join(files[0].parentPath,files[0].name)
    const prefix = await readFile(path)
    const rawPrefix = await plain(prefix,encoding)
    const base = parse(rawPrefix)
    await check(base)
    expect(base.some(e => e.type === 'tool/result')).toBe(false)
    const call = base.find(e => e.type === 'tool/call')!
    expect(call.data.callId).toBe('u39-old')
    await writeFile(join(gates,'release-result'),'go')
    await expect.poll(() => provider.seen.length,wait).toBe(2)
    expect(JSON.stringify(provider.seen[1].results)).toContain('RESULT_ALPHA')
    await first.host.flush(sessionId)
    await first.host.crash()
    const full = await readFile(path)
    expect(full.subarray(0,prefix.length).equals(prefix)).toBe(true)
    const suffix = (await plain(full,encoding)).subarray(rawPrefix.length).toString().trimEnd().split('\n')
    const index = suffix.findIndex(line => JSON.parse(line).type === 'tool/result')
    expect(index).toBeGreaterThanOrEqual(0)
    const count = index + Number(mode === 'preserve')
    expect(suffix[count]).toBeDefined()
    const complete = suffix.slice(0,count).map(s => s + '\n').join('')
    const fragment = Buffer.from(suffix[count]).subarray(0,12)
    const intact = Buffer.concat([rawPrefix,Buffer.from(complete)])
    const fragmentPayload = Buffer.concat([Buffer.from(complete),fragment])
    // The final Zstd checksum byte is absent, but complete decoded lines can survive.
    const frame = encoding === 'none' ? fragmentPayload : (await compressZstdFrame(fragmentPayload)).subarray(0,-1)
    const torn = Buffer.concat([prefix,frame])
    if (encoding === 'zstd') expect(scanZstdFrames(torn).tornStart).toBe(prefix.length)
    await writeFile(path,torn)
    const framing = JSON.parse(execFileSync(join(unit, '../../../lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge'), ['--framing'], {
      encoding: 'utf8', input: JSON.stringify({id:1, input:[Array.from(fragmentPayload)]}) + '\n',
    })).output
    expect(framing).toEqual({seen:fragmentPayload.length, committed:intact.length - rawPrefix.length, records:count})
    const retained = parse(intact)
    await check(retained)
    const saved = mode === 'preserve' ? outcome(retained) : null
    if (!saved) expect(retained.some(e => e.type === 'tool/result')).toBe(false)
    const second = await boot()
    const cold = await history(second.rpc)
    await check(cold)
    expect(cold.slice(0,retained.length)).toEqual(retained)
    const passive = outcome(cold)
    expect(cold.filter(e => e.type === 'turn/end').map(e => e.data.reason.kind)).toEqual(['interrupted'])
    expect((await readFile(path)).equals(torn)).toBe(true)
    expect(await second.rpc('session/prompt',original)).toEqual({accepted:true})
    await second.host.flush(sessionId)
    const repaired = parse(await plain(await readFile(path),encoding))
    expect(repaired.slice(0,retained.length)).toEqual(retained)
    const persisted = outcome(repaired)
    await check(repaired)
    expect(provider.seen).toHaveLength(2)
    const beforeWake = (await markers()).length
    expect(await second.rpc('session/prompt', prompt('U39_REVIEW'))).toEqual({accepted:true})
    await expect.poll(() => provider.seen.filter(s => s.review).length,wait).toBe(1)
    const modelResult = provider.seen.find(s => s.review)!.results
    expect(modelResult.map(r => r.tool_use_id)).toEqual(['u39-old'])
    const sawUnknown = JSON.stringify(modelResult[0].content).includes('Its outcome is unknown')
    expect(Boolean(modelResult[0].is_error)).toBe(sawUnknown)
    if (!sawUnknown) expect(JSON.stringify(modelResult[0].content)).toContain('RESULT_ALPHA')
    if (mode !== 'preserve') await checkpoint(second.host,'u39-new-pending')
    if (mode !== 'preserve') await check(await history(second.rpc))
    const beforeAnswer = (await markers()).length
    if (mode !== 'preserve') await writeFile(join(gates,'u39-new'), mode === 'allow' ? 'allowed-once' : 'rejected')
    await expect.poll(async () => (await history(second.rpc)).filter(e => e.type === 'turn/end').map(e => e.data.reason.kind),wait).toEqual(['interrupted','completed'])
    await second.host.flush(sessionId)
    const final = parse(await plain(await readFile(path),encoding))
    await check(final)
    const asks = final.filter(e => e.type === 'approval/asked')
    expect(asks.map(e => e.data.callId)).toEqual(mode === 'preserve' ? ['u39-old'] : ['u39-old','u39-new'])
    const decisions = final.filter(e => e.type === 'approval/decided')
    expect(decisions.map(e => e.data.id)).toEqual(asks.map(e => e.data.id))
    if (mode !== 'preserve') {
      const nextResult = provider.seen.at(-1)!.results.find(r => r.tool_use_id === 'u39-new')!
      expect(Boolean(nextResult.is_error)).toBe(mode === 'deny')
      if (mode === 'allow') expect(JSON.stringify(nextResult.content)).toContain('RESULT_ALPHA')
    }
    await second.host.crash()
    const third = await boot()
    const last = await history(third.rpc)
    await check(last)
    expect(last.slice(0,final.length)).toEqual(final)
    expect(cursor).toBe(frames.length)
    const runs = await markers()
    expect(runs).toEqual(mode === 'allow' ? [[first.host.pid,'u39-old','ARG_ALPHA'],[second.host.pid,'u39-new','ARG_ALPHA']] : [[first.host.pid,'u39-old','ARG_ALPHA']])
    expect(provider.seen).toHaveLength(mode === 'preserve' ? 3 : 4)
    expect(provider.errors).toEqual([])
    const trace = { oldId: call.data.callId, seq: call.seq, saved, passive, persisted, lastBoot: outcome(last),
      oldGrant: asks[0].data.id, freshAsk: asks[1]?.data.id ?? '', decisions: decisions.map(e => e.data.outcome),
      beforeWake, beforeAnswer, executions: runs.map(r => r[1]), sawUnknown }
    function judge(output: object, reason?: string) {
      const reply = execFileSync(join(unit,'../../../lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge'), { encoding:'utf8', input: JSON.stringify({id:1,input:mode,output}) + '\n' })
      expect(JSON.parse(reply)).toMatchObject(reason ? { verdict:'reject', reason } : { verdict:'accept' })
    }
    judge(trace)
    judge({...trace,lastBoot:{...trace.lastBoot,source:call.seq+1}},'wrong recovery')
    judge({...trace,beforeWake:2},'premature execution')
    judge({...trace,sawUnknown:!sawUnknown},'model history')
    judge({...trace,executions:[...trace.executions,'u39-old']},'wrong effects')
    if (mode !== 'preserve') judge({...trace,freshAsk:trace.oldGrant},'inherited grant')
  } catch (error) {
    throw new Error(String(error) + '\n' + JSON.stringify({seen:provider.seen,errors:provider.errors,messages:hosts.at(-1)?.messages}) + '\n' + hosts.at(-1)?.log().slice(-1500), { cause:error })
  } finally {
    try { await Promise.all(hosts.map(h => h.close())) } finally {
      try { await provider.close() } finally { await rm(world,{recursive:true,force:true}) }
    }
  }
}, 85000)
