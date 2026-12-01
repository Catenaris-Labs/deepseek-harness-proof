import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import WebSocket from 'ws'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type { JobFollowFrame, JobListFrame } from '@deepseek-ai/dsh-api-job-controller/types'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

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
  let readSaved = false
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
        readSaved = JSON.stringify(results[1].content).includes(saved)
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
    readSaved: () => readSaved,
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
/** The job's durable facts, with its ID and owner reported only as matching or not. */
function facts(events: readonly SessionEvent[], jobId: string, owner: string) {
  const regs = events.filter(e => e.type === 'job/registered')
  const reg = regs[0]?.data
  const settled = events.filter(e => e.type === 'job/settled')
  const readCalls = events.filter(e => e.type === 'tool/call' && e.data.name === 'job_output')
  const reads = events.filter(e => e.type === 'tool/result' && e.data.message.toolCallId === 'u38-read')
  const notices = events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'tool-jobs' ? [e.data] : [])
  return {
    registrations: regs.length, id: reg?.jobId === jobId, owner: reg?.owner === owner,
    toolCall: reg ? [reg.toolCall?.callId, reg.toolCall?.rootCallId] : null,
    settlements: settled.map(e => {
      const { cause, status, producerReported, finishedAt, detail, ...rest } = e.data as typeof e.data & { detail?: string }
      return { cause: String(cause), status, producerReported, detailInterrupted: !!detail?.includes('interrupted'),
        sameRegistration: !!reg && Object.entries(reg).every(([k, v]) => JSON.stringify((rest as Record<string, unknown>)[k]) === JSON.stringify(v)),
        afterStart: !!reg && finishedAt >= reg.startedAt }
    }),
    readCalls: readCalls.map(e => JSON.parse(e.data.arguments).job_id === jobId),
    reads: reads.map(e => JSON.stringify(e.sourceEventSeqs) === JSON.stringify(readCalls.map(c => c.seq))),
    saved: reads.flatMap(e => markers(JSON.stringify(e.data.message.content))),
    noticeOutput: notices.flatMap(m => markers(JSON.stringify(m.content))),
    noticesNameJob: notices.map(m => JSON.stringify(m.content).includes(jobId)),
    tailStored: JSON.stringify(events).includes(ring),
  }
}

const cases = [
  { mode: 'running', wide: false }, { mode: 'completed', wide: false },
  { mode: 'killed', wide: false }, { mode: 'completed', wide: true },
] as const

// Observe one job outcome across a stopped Turn and two Host crashes. Host processes are
// reported as `first`, `second`, `third`; nothing here consults the model.
async function observe({ mode, wide }: { mode: typeof cases[number]['mode']; wide: boolean }) {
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
    const accepted = await first.rpc('session/prompt', prompt)
    await Promise.race([provider.parked, new Promise<never>((_, reject) => {
      const signal = AbortSignal.timeout(wait)
      signal.addEventListener('abort', () => reject(new Error('Model did not read job output. ' + provider.errors.join('\n'))), { once: true })
    })])
    const id = provider.id()
    const target = { jobId: id, sessionId }
    const pid = (n: number) => ['first', 'second', 'third'][hosts.findIndex(h => h.pid === n)] ?? 'other'
    const readRuns = async () => (await readFile(effects,'utf8')).trim().split('\n').filter(Boolean)
      .map(row => JSON.parse(row) as [number, string]).map(([n, key]) => [pid(n), key === id])
    const frames: unknown[] = []
    async function check(host: RealHost) {
      if (host === first.host) await host.flush(sessionId)
      const record = facts(await physicalLog(sessions,sessionId), id, sessionId)
      frames.push({ saved: record.saved, notice: record.noticeOutput,
        status: record.settlements.find(s => s.producerReported)?.status ?? null, runs: await readRuns() })
    }
    await check(first.host)
    const cancelled = await first.rpc('session/cancel', { sessionId })
    await expect.poll(() => first.host.messages.find(m => m.type === 'checkpoint' && m.sessionId === sessionId)?.boundary, { timeout: wait }).toBeTruthy()
    const afterStop = first.host.messages.find(m => m.type === 'checkpoint' && m.sessionId === sessionId)!.boundary
    await check(first.host)
    let killed: unknown = null
    if (mode === 'completed') await writeFile(join(world,'complete'),'finish')
    if (mode === 'killed') killed = await first.rpc('job/kill', target)
    const live = await stream(first.url, 'job/follow', target, v => mode === 'running'
      ? v.type === 'output' && v.chunks.some(c => c.text.includes(ring)) : v.type === 'status')
    const views = live.items.flatMap(v => v.type === 'opened' || v.type === 'status' ? [v.job] : [])
    const chunks = live.items.flatMap(v => v.type === 'output' ? v.chunks : [])
    // Whether a running status precedes the terminal one depends on when the stream opens.
    const follow = { error: live.error ?? null, status: views.at(-1)?.status ?? null,
      views: views.every(v => v.id === id && v.owner === sessionId),
      chunks: chunks.map(c => ({ channel: c.channel, markers: markers(c.text), bytes: c.text.length })) }
    if (mode !== 'running') await expect.poll(() => provider.noticeReplies(), { timeout: wait }).toBe(1)
    await expect.poll(async () => (await first.rpc<{running: boolean}>('session/state', { sessionId })).running, { timeout: wait }).toBe(false)
    await first.host.flush(sessionId)
    const before = await physicalLog(sessions, sessionId)
    const disk = facts(before, id, sessionId)
    await check(first.host)
    const turnEnds = before.filter(e => e.type === 'turn/end').map(e => e.data.reason.kind)
    const originalRequests = [...provider.requests]
    const cold = []
    await first.host.crash()
    const interrupted = (events: readonly SessionEvent[]) =>
      events.filter(e => e.type === 'job/settled' && String(e.data.cause) === 'interrupted').map(e => JSON.stringify(e))
    let firstRepair: string[] | undefined
    for (let i = 0; i < 2; i++) {
      const next = await boot()
      const log = await next.rpc<{ records: { type: string; event: SessionEvent }[]; hasMore: boolean }>('session/events',
        { address: { kind: 'session', sessionId }, maxMessages: 80 })
      const events = log.records.map(r => r.event)
      const roster = await stream(next.url, 'job/list', { sessionId }, v => v.type === 'rows')
      const followed = await stream(next.url, 'job/follow', target, () => false)
      let killError = ''
      try { await next.rpc('job/kill', target) } catch (error) { killError = String(error) }
      const servedRepair = interrupted(events)
      const diskRepair = interrupted(await physicalLog(sessions, sessionId))
      const read = { complete: !log.hasMore, prefixKept: JSON.stringify(events.slice(0, before.length)) === JSON.stringify(before),
        servedRepairs: servedRepair.length, diskRepairs: diskRepair.length,
        diskFacts: JSON.stringify(facts(await physicalLog(sessions, sessionId), id, sessionId)) === JSON.stringify(disk),
        history: facts(events, id, sessionId),
        listed: roster.items.some(v => v.type === 'rows' && v.jobs.some(j => j.id === id)),
        rosterEmpty: roster.items[0]?.type === 'rows' && roster.items[0].jobs.length === 0,
        followMissing: followed.items.length === 0 && !!followed.error?.message.includes('unknown job ' + id),
        killMissing: killError.includes('job/not-found') }
      await check(next.host)
      const retried = await next.rpc('session/prompt', prompt)
      await next.host.flush(sessionId)
      const repaired = interrupted(await physicalLog(sessions, sessionId))
      cold.push({ ...read, retried, repairs: repaired.length,
        sameRepair: firstRepair === undefined || JSON.stringify(repaired) === JSON.stringify(firstRepair),
        running: (await next.rpc<{ running: boolean }>('session/state', { sessionId })).running,
        factsAfterRetry: JSON.stringify(facts(await physicalLog(sessions, sessionId), id, sessionId)) === JSON.stringify(disk) })
      firstRepair = repaired
      await check(next.host)
      if (i === 0) await next.host.crash()
    }
    return { accepted, readSaved: provider.readSaved(), cancelled, afterStop, killed, follow, turnEnds,
      requests: originalRequests, disk, frames, cold, runs: await readRuns(), processes: new Set(hosts.map(h => h.pid)).size,
      requestsAfterCrash: provider.requests.length - originalRequests.length, providerErrors: provider.errors }
  } catch (error) {
    throw new Error(String(error) + '\n' + provider.errors.join('\n') + '\n' + hosts.at(-1)?.log().slice(-2200), { cause: error })
  } finally {
    try { await Promise.all(hosts.map(h => h.close())) } finally {
      try { await provider.close() } finally { await rm(world, { recursive: true, force: true }) }
    }
  }
}

const inputs = (requestedInputs() as typeof cases[number][] | undefined) ?? [...cases]
it.each(inputs)('recovers a local $mode job (large output: $wide)', input =>
  compareInputs(pathToFileURL(join(unit, '../../../lean/properties/recovery/unit38-job-host-crash/.lake/build/bin/unit38-judge')),
    '--observe', [input], observe), 90_000)
