import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import WebSocket from 'ws'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type { JobFollowFrame, JobListFrame } from '@deepseek-ai/dsh-api-job-controller/types'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

const unit = process.env.DSH_UNIT38_DIR!
const wait = 16000
const saved = 'U38_SAVED'
const ring = 'U38_TAIL'

async function model() {
  const parked = Promise.withResolvers<void>()
  let noticeReplies = 0
  const errors: string[] = []
  const requests: number[] = []
  let jobId = ''
  const server = createServer(async (req, res) => {
    try {
      if (!req.url?.endsWith('/messages') || req.method !== 'POST') { res.writeHead(404).end(); return }
      let body = ''
      for await (const part of req) body += part
      const blocks = JSON.parse(body).messages.flatMap((m: { content: unknown[] }) => m.content)
      const results = blocks.filter((b: { type: string }) => b.type === 'tool_result')
      requests.push(results.length)
      const start = { type: 'message_start', message: { id: randomUUID(), usage: { input_tokens: 10, output_tokens: 0 } } }
      const send = (e: object) => res.write('data: ' + JSON.stringify(e) + '\n\n')
      res.writeHead(200, { 'content-type': 'text/event-stream' })
      send(start)
      if (blocks.some((b: { type: string; text?: string }) => b.type === 'text' && b.text?.includes('background job ' + jobId))) {
        noticeReplies++
        send({ type: 'content_block_start', index: 0, content_block: { type: 'text', text: 'U38_NOTICE_DONE' } })
        send({ type: 'content_block_stop', index: 0 })
        send({ type: 'message_delta', delta: { stop_reason: 'end_turn' }, usage: { output_tokens: 2 } })
        send({ type: 'message_stop' })
        res.end()
        return
      }
      if (results.length === 2) {
        expect(JSON.stringify(results[1].content)).toContain(saved)
        parked.resolve()
        return
      }
      expect(results.length).toBeLessThan(2)
      if (results.length) {
        const match = /bash-[a-f0-9]{16}/u.exec(JSON.stringify(results[0].content))
        if (!match) throw new Error('No job id in the starter result: ' + JSON.stringify(results[0].content))
        jobId = match[0]
      }
      const read = results.length === 1
      send({ type: 'content_block_start', index: 0, content_block: { type: 'tool_use', id: read ? 'u38-read' : 'u38-start',
        name: read ? 'job_output' : 'unit38_start', input: {} } })
      send({ type: 'content_block_delta', index: 0, delta: { type: 'input_json_delta', partial_json: JSON.stringify(read ? { job_id: jobId } : {}) } })
      send({ type: 'content_block_stop', index: 0 })
      send({ type: 'message_delta', delta: { stop_reason: 'tool_use' }, usage: { output_tokens: 3 } })
      send({ type: 'message_stop' })
      res.end()
    } catch (error) { errors.push(String(error)); res.destroy() }
  })
  await new Promise<void>((ok, fail) => { server.once('error', fail); server.listen(0, '127.0.0.1', ok) })
  const address = server.address()
  if (!address || typeof address === 'string') throw new Error('Missing fixture address')
  return { url: 'http://127.0.0.1:' + address.port, parked: parked.promise, requests, errors, noticeReplies: () => noticeReplies, id: () => jobId,
    async close() { const end = new Promise<void>(ok => server.close(() => ok())); server.closeAllConnections(); await end } }
}

type Item = JobFollowFrame | JobListFrame
async function stream(url: string, endpoint: string, request: object, stop: (v: Item) => boolean) {
  const login = await fetch(url, { redirect: 'manual' })
  const cookie = login.headers.get('set-cookie')?.split(';')[0]
  if (!cookie || login.status !== 303) throw new Error('Missing local stream login')
  const target = new URL('/api/remote.mux', url)
  target.protocol = 'ws:'
  const socket = new WebSocket(target, { headers: { cookie } })
  const streamId = randomUUID()
  const items: Item[] = []
  try {
    return await new Promise<{ items: Item[]; error?: { message: string; code: string } }>((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('Stream timed out: ' + endpoint)), wait)
      socket.once('close', () => { clearTimeout(timer); reject(new Error('Stream closed: ' + endpoint)) })
      socket.once('error', reject)
      socket.once('open', () => socket.send(JSON.stringify({ type: 'open', streamId, endpoint, payload: { args: { request } } })))
      socket.on('message', raw => {
        const f = JSON.parse(raw.toString())
        if (f.streamId !== streamId) return
        if (f.type === 'item') { items.push(f.value); if (stop(f.value)) resolve({ items }) }
        if (f.type === 'end') resolve({ items })
        if (f.type === 'error') resolve({ items, error: f.error })
      })
    })
  } finally { socket.close() }
}

function markers(text: string) {
  return (text.match(/U38_SAVED|U38_TAIL/gu) ?? []).map(x => x === saved ? 'read' : 'ring')
}
function facts(events: readonly SessionEvent[]) {
  const regs = events.filter(e => e.type === 'job/registered')
  expect(regs).toHaveLength(1)
  const reg = regs[0].data
  expect(reg.toolCall).toMatchObject({ callId: 'u38-start', rootCallId: 'u38-start' })
  const settled = events.filter(e => e.type === 'job/settled')
  expect(settled.length).toBeLessThanOrEqual(1)
  for (const e of settled) {
    const interrupted = String(e.data.cause) === 'interrupted'
    expect(e.data).toMatchObject({ ...reg, producerReported: !interrupted })
    if (interrupted) expect(e.data).toMatchObject({ status: 'failed', detail: expect.stringContaining('interrupted') })
    expect(e.data.finishedAt).toBeGreaterThanOrEqual(reg.startedAt)
  }
  const readCalls = events.filter(e => e.type === 'tool/call' && e.data.name === 'job_output')
  expect(readCalls).toHaveLength(1)
  expect(JSON.parse(readCalls[0].data.arguments)).toMatchObject({ job_id: reg.jobId })
  const reads = events.filter(e => e.type === 'tool/result' && e.data.message.toolCallId === 'u38-read')
  expect(reads).toHaveLength(1)
  expect(reads[0].sourceEventSeqs).toEqual([readCalls[0].seq])
  const notices = events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'tool-jobs' ? [e.data] : [])
  const noticeOutput = notices.flatMap(m => markers(JSON.stringify(m.content)))
  const tailStored = JSON.stringify(events).includes(ring)
  expect(tailStored).toBe(noticeOutput.includes('ring'))
  for (const message of notices) expect(JSON.stringify(message.content)).toContain(reg.jobId)
  return { id: reg.jobId, owner: reg.owner, settlement: settled.find(e => e.data.producerReported)?.data.status ?? null,
    saved: markers(JSON.stringify(reads[0].data.message.content)), noticeOutput }
}

const cases = [
  { mode: 'running', wide: false }, { mode: 'completed', wide: false },
  { mode: 'killed', wide: false }, { mode: 'completed', wide: true },
] as const

it.each(cases)('recovers a local $mode job (large output: $wide)', async ({ mode, wide }) => {
  const plan = JSON.parse(execFileSync(join(unit, '../../../lean/properties/recovery/unit38-job-host-crash/.lake/build/bin/unit38-judge'), ['--predict'], {
    input: JSON.stringify({id: 1, input: {mode, wide}}) + '\n', encoding: 'utf8',
  })).output
  const expected = JSON.parse(execFileSync(join(unit, '../../../lean/properties/recovery/unit38-job-host-crash/.lake/build/bin/unit38-judge'), ['--steps'], {
    input: JSON.stringify({id: 1, input: {mode, wide}}) + '\n', encoding: 'utf8',
  })).output
  const world = await realpath(await mkdtemp(join(tmpdir(), 'dsh-unit38-')))
  const sessions = join(world, 'sessions'), workspace = join(world, 'workspace'), effects = join(world, 'effects')
  const hosts: RealHost[] = []
  const provider = await model()
  try {
    await mkdir(workspace)
    await writeFile(effects, '')
    await copyFile(join(unit,'producer.mjs'), join(world,'producer.mjs'))
    await copyFile(join(unit,'../unit21-host-crash-recovery/crash-barrier.mjs'), join(world,'flush.mjs'))
    const overlay = join(world,'local.yml')
    await writeFile(overlay, `- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(sessions)}
    compression: none
- id: session-title-llm
  disabled: true
- id: session-log-deepseek
  config:
    enabled: false
- insert:
    - id: u38-producer
      name: ./producer.mjs
    - id: u38-flush
      name: ./flush.mjs
`)
    async function boot() {
      const host = launchWebHost(world, provider.url, overlay, { DSH_U38_EFFECTS: effects, DSH_U38_COMPLETE:join(world,'complete'), DSH_U38_MODE: mode, DSH_U38_WIDE: wide ? 'yes' : 'no' })
      hosts.push(host)
      const url = await host.ready
      return { host, url, rpc: await authenticate(url) }
    }
    const first = await boot()
    const { workspace: { workspaceId } } = await first.rpc<{ workspace: { workspaceId: string } }>('workspace/create', { path: workspace })
    const { sessionId } = await first.rpc<{sessionId: string}>('session/create', { workspaceId })
    const prompt = { sessionId, requestId: randomUUID(), mode: 'queue', content: [{ type: 'text', text: 'Run the local job probe.' }] }
    expect(await first.rpc('session/prompt', prompt)).toEqual({ accepted: true })
    await Promise.race([provider.parked, new Promise<never>((_, reject) => {
      const signal = AbortSignal.timeout(wait)
      signal.addEventListener('abort', () => reject(new Error('Model did not read job output. ' + provider.errors.join('\n'))), { once: true })
    })])
    const id = provider.id()
    const target = { jobId: id, sessionId }
    let frame = 0
    async function check(host: RealHost) {
      if (host === first.host) await host.flush(sessionId)
      const record = facts(await physicalLog(sessions,sessionId))
      const runs = (await readFile(effects,'utf8')).trim().split('\n').filter(Boolean).map(row => JSON.parse(row))
      expect(record.id).toBe(id)
      expect(record.owner).toBe(sessionId)
      expect(runs.every(([pid,key]) => pid === first.host.pid && key === id)).toBe(true)
      expect({saved:record.saved, notice:record.noticeOutput, status:record.settlement, runs:runs.length}).toEqual(expected[frame++])
    }
    await check(first.host)
    expect(await first.rpc('session/cancel', { sessionId })).toEqual({ accepted: true })
    await expect.poll(() => first.host.messages.find(m => m.type === 'checkpoint' && m.sessionId === sessionId)?.boundary, { timeout: wait }).toBe('running')
    const afterStop = first.host.messages.find(m => m.type === 'checkpoint' && m.sessionId === sessionId)!.boundary
    await check(first.host)
    if (mode === 'completed') await writeFile(join(world,'complete'),'finish')
    if (mode === 'killed') expect(await first.rpc('job/kill', target)).toEqual({ outcome: 'requested' })
    const live = await stream(first.url, 'job/follow', target, v => mode === 'running'
      ? v.type === 'output' && v.chunks.some(c => c.text.includes(ring)) : v.type === 'status')
    expect(live.error).toBeUndefined()
    const views = live.items.flatMap(v => v.type === 'opened' || v.type === 'status' ? [v.job] : [])
    expect(views.length).toBe(mode === 'running' ? 1 : 2)
    for (const view of views) expect(view).toMatchObject({ id, owner: sessionId })
    const chunks = live.items.flatMap(v => v.type === 'output' ? v.chunks : [])
    expect(chunks.map(c => c.channel)).toEqual(['stdout','stdout'])
    expect(chunks.map(c => c.text)).toEqual([saved + '\n', ring + (wide ? '.'.repeat(4096) : '') + '\n'])
    const liveOutput = chunks.flatMap(c => markers(c.text))
    expect(liveOutput).toEqual(plan.live)
    if (mode !== 'running') await expect.poll(() => provider.noticeReplies(), { timeout: wait }).toBe(1)
    await expect.poll(async () => (await first.rpc<{running: boolean}>('session/state', { sessionId })).running, { timeout: wait }).toBe(false)
    await first.host.flush(sessionId)
    const before = await physicalLog(sessions, sessionId)
    const disk = facts(before)
    await check(first.host)
    expect(before.filter(e => e.type === 'turn/end').map(e => e.data.reason.kind)).toEqual(mode === 'running' ? ['aborted'] : ['aborted','completed'])
    if (mode !== 'running') {
      const settlement = before.find(e => e.type === 'job/settled')
      expect(settlement?.data.cause).toBe(mode === 'killed' ? 'kill' : 'producer')
    }
    const originalRequests = [...provider.requests]
    expect(originalRequests.slice(0,3)).toEqual([0,1,2])
    expect(originalRequests.length).toBe(mode === 'running' ? 3 : 4)
    const cold = []
    await first.host.crash()
    const patched = process.env.DSH_JOB_AUDIT_BASELINE !== 'original'
    function audit(events: readonly SessionEvent[]) {
      return events.filter(e => e.type === 'job/settled' && String(e.data.cause) === 'interrupted')
    }
    let firstAudit: readonly SessionEvent[] | undefined
    for (let i = 0; i < 2; i++) {
      const next = await boot()
      const log = await next.rpc<{ records: { type: string; event: SessionEvent }[]; hasMore: boolean }>('session/events',
        { address: { kind: 'session', sessionId }, maxMessages: 80 })
      expect(log.hasMore).toBe(false)
      const events = log.records.map(r => r.event)
      expect(audit(events)).toEqual(firstAudit ?? [])
      expect(audit(await physicalLog(sessions, sessionId))).toEqual(firstAudit ?? [])
      expect(events.slice(0,before.length)).toEqual(before)
      expect(facts(await physicalLog(sessions, sessionId))).toEqual(disk)
      const roster = await stream(next.url, 'job/list', { sessionId }, v => v.type === 'rows')
      expect(roster.items[0]).toMatchObject({ type: 'rows', jobs: [] })
      const follow = await stream(next.url, 'job/follow', target, () => false)
      expect(follow.items).toEqual([])
      expect(follow.error?.message).toContain('unknown job ' + id)
      let killError = ''
      try { await next.rpc('job/kill', target) } catch (error) { killError = String(error) }
      cold.push({ history: facts(events), listed: roster.items.some(v => v.type === 'rows' && v.jobs.some(j => j.id === id)),
        followMissing: !!follow.error?.message.includes(id), killMissing: killError.includes('job/not-found') })
      const recovered = cold.at(-1)!
      await check(next.host)
      expect([recovered.listed, recovered.followMissing, recovered.history.saved, recovered.history.noticeOutput])
        .toEqual([plan.listed, plan.missing, plan.saved, plan.notice])
      expect(await next.rpc('session/prompt', prompt)).toEqual({ accepted: true })
      await next.host.flush(sessionId)
      const repaired = audit(await physicalLog(sessions, sessionId))
      expect(repaired).toHaveLength(mode === 'running' && patched ? 1 : 0)
      if (firstAudit) expect(repaired).toEqual(firstAudit)
      firstAudit = repaired
      expect(await next.rpc('session/state', { sessionId })).toMatchObject({ running: false })
      expect(facts(await physicalLog(sessions, sessionId))).toEqual(disk)
      await check(next.host)
      if (i === 0) await next.host.crash()
    }
    const runs = (await readFile(effects,'utf8')).trim().split('\n').map(line => JSON.parse(line))
    expect(frame).toBe(expected.length)
    expect(runs).toEqual([[first.host.pid,id]])
    expect(new Set(hosts.map(h => h.pid)).size).toBe(3)
    expect(provider.requests).toEqual(originalRequests)
    expect(provider.errors).toEqual([])
    const trace = { id, owner: sessionId, disk, afterStop, liveStatus: views.at(-1)?.status, liveOutput,
      originalRuns: runs.filter(([pid]) => pid === first.host.pid).length,
      laterRuns: runs.filter(([pid]) => pid !== first.host.pid).length, cold }
    function judge(output: object, reason?: string) {
      const answer = execFileSync(join(unit,'../../../lean/properties/recovery/unit38-job-host-crash/.lake/build/bin/unit38-judge'), {
        encoding: 'utf8', input: JSON.stringify({ id: 1, input: wide ? 'completed-large' : mode, output }) + '\n' })
      expect(JSON.parse(answer), JSON.stringify(output)).toMatchObject(reason ? { verdict: 'reject', reason } : { verdict: 'accept' })
    }
    judge(trace)
    judge({ ...trace, laterRuns: 1 }, 'producer replayed')
    judge({ ...trace, afterStop: 'killed' }, 'wrong precrash job')
    judge({ ...trace, cold: [{ ...cold[0], listed: true },cold[1]] }, 'stale live job')
    judge({ ...trace, cold: [{ ...cold[0], history: { ...disk, settlement: mode === 'running' ? 'completed' : null } },cold[1]] }, 'wrong cold history')
    judge({ ...trace, cold: [cold[0],{ ...cold[1], history: { ...disk, saved: ['read','ring'] } }] }, 'wrong cold history')
    judge({ ...trace, cold: [cold[0],{ ...cold[1], followMissing: false }] }, 'stale live job')
    judge({ ...trace, cold: [{ ...cold[0], history: { ...disk, id: 'another-job' } },cold[1]] }, 'wrong cold history')
    console.info(mode, JSON.stringify({ id, afterStop, liveOutput, disk, cold, runs }))
  } catch (error) {
    throw new Error(String(error) + '\n' + provider.errors.join('\n') + '\n' + hosts.at(-1)?.log().slice(-2200), { cause: error })
  } finally {
    try { await Promise.all(hosts.map(h => h.close())) } finally {
      try { await provider.close() } finally { await rm(world, { recursive: true, force: true }) }
    }
  }
}, 90000)
