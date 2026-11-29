import { randomUUID } from 'node:crypto'
import { appendFile, copyFile, cp, mkdir, mkdtemp, readFile, realpath, rename, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type { SessionState } from '@deepseek-ai/dsh-api-session-controller/types'
import { inboxProjectionDefinition } from '../../../../packages/core/agent-loop/src/inbox.ts'
import { authenticate, launchWebHost, type RealHost } from './web-host.ts'

import { scanAppend } from './zstd-prefix.ts'

const lead = 'STEER_TEST_LEAD'
const target = 'STEER_TEST_TARGET'
const claimTarget = 'U21_CLAIMED' // Unit 21's pre-step barrier
const wake = 'STEER_TEST_WAKE'
const limit = 18_000
const patched = process.env.DSH_TEST_PATCHED === '1'

async function provider() {
  const calls: string[][] = []
  const server = createServer(async (req, res) => {
    let body = ''
    for await (const chunk of req) body += chunk
    const input = JSON.parse(body)
    const main = input.tools?.some((tool: { name: string }) => tool.name === 'bash')
    const users = input.messages.filter((m: { role: string }) => m.role === 'user')
      .flatMap((m: { content: { type: string, text: string }[] }) => m.content)
      .filter((b: { type: string }) => b.type === 'text').map((b: { text: string }) => b.text)
      .filter((text: string) => [lead, target, claimTarget, wake].includes(text))
    if (main) calls.push(users)
    res.writeHead(200, { 'content-type': 'text/event-stream' })
    const send = (event: object) => res.write('data: ' + JSON.stringify(event) + '\n\n')
    send({ type: 'message_start', message: { id: 'fixture', model: 'deepseek-v4-flash', usage: { input_tokens: 8, output_tokens: 0 } } })
    if (main && users.at(-1) === lead) return // Hold the source turn until that process exits.
    send({ type: 'content_block_start', index: 0, content_block: { type: 'text', text: 'done' } })
    send({ type: 'content_block_stop', index: 0 })
    send({ type: 'message_delta', delta: { stop_reason: 'end_turn' }, usage: { output_tokens: 1 } })
    send({ type: 'message_stop' })
    res.end()
  })
  await new Promise<void>((resolve, reject) => { server.once('error', reject); server.listen(0, '127.0.0.1', resolve) })
  const addr = server.address()
  if (!addr || typeof addr === 'string') throw new Error('No loopback port')
  return {
    calls, url: 'http://127.0.0.1:' + addr.port, close: async () => {
      const closed = new Promise<void>(resolve => server.close(() => resolve()))
      server.closeAllConnections()
      await closed
    }
  }
}

type Rpc = Awaited<ReturnType<typeof authenticate>>
async function history(rpc: Rpc, sessionId: string) {
  const result = await rpc<{ records: { type: string, event: SessionEvent }[], hasMore: boolean }>(
    'session/events', { address: { kind: 'session', sessionId }, maxMessages: 80 })
  expect(result.hasMore).toBe(false)
  expect(result.records.every(r => r.type === 'event')).toBe(true)
  return result.records.map(r => r.event)
}

for (const mode of ['jsonl', 'zstd-small', 'zstd-48k', 'zstd-56k', 'claim', 'sqlite-before', 'sqlite-middle', 'sqlite-commit'] as const) {
  it(mode + ' cold delivery', async () => {
    const base = await realpath(await mkdtemp(join(tmpdir(), 'dsh-delivery-')))
    const world = join(base, 'world')
    const store = join(world, 'storage')
    const overlay = join(world, 'overlay.yml')
    const backend = mode.startsWith('sqlite') ? 'sqlite' : 'jsonl'
    const zstd = mode.startsWith('zstd-')
    const padding = mode === 'zstd-48k' ? 48 * 1024 : mode === 'zstd-56k' ? 56 * 1024 : 0
    const interruptedTransaction = mode === 'sqlite-before' || mode === 'sqlite-middle'
    const content = mode === 'claim' ? claimTarget : target
    const llm = await provider()
    const hosts: RealHost[] = []
    const start = async (writer: boolean) => {
      const host = launchWebHost(world, llm.url, overlay, writer ? {
        DSH_UNIT21_CHECKPOINT: mode === 'claim' ? 'claimed' : 'none',
        NODE_OPTIONS: '--import=' + pathToFileURL(join(world, 'storage-witness.mjs')).href,
        DSH_TEST_BACKEND: backend, DSH_TEST_SQL_CUT: mode,
      } : {})
      hosts.push(host)
      return { host, rpc: await authenticate(await host.ready) }
    }
    try {
      await mkdir(join(world, 'workspace'), { recursive: true })
      for (const name of ['crash-barrier.mjs', 'storage-witness.mjs']) {
        await copyFile(new URL('./' + name, import.meta.url), join(world, name))
      }
      await writeFile(overlay, [
        '- id: session-persistence-jsonl',
        ...(backend === 'sqlite' ? [
          '  disabled: true', '- insert:', '    - id: steer-sqlite',
          "      name: '@deepseek-ai/dsh-session-persistence-sqlite'",
          '      config:', '        root: ' + JSON.stringify(store), '        compression: none', '        frameEvents: 1',
        ] : ['  config:', '    root: ' + JSON.stringify(store), ...(zstd ? [] : ['    compression: none'])]),
        '- id: session-log-deepseek', '  config:', '    enabled: false',
        '- id: session-title-llm', '  disabled: true',
        '- insert:', '    - id: steer-crash-checkpoint', '      name: ./crash-barrier.mjs', '',
      ].join('\n'))
      const first = await start(true)
      const workspace = await first.rpc<{ workspace: { workspaceId: string } }>('workspace/create', { path: join(world, 'workspace') })
      const { sessionId } = await first.rpc<{ sessionId: string }>('session/create', { workspaceId: workspace.workspace.workspaceId })
      const requestId = randomUUID()
      const submit = (rpc: Rpc, text: string, id: string) => rpc('session/prompt', {
        sessionId, requestId: id, mode: 'queue', content: [{ type: 'text', text },
          ...(padding && text === target ? [{ type: 'text', text: 'x'.repeat(padding) }] : [])],
      })
      const state = (rpc: Rpc) => rpc<SessionState>('session/state', { sessionId })
      if (mode !== 'claim') {
        expect(await submit(first.rpc, lead, randomUUID())).toEqual({ accepted: true })
        await expect.poll(() => llm.calls.flat(), { timeout: limit }).toContain(lead)
      }
      expect(await submit(first.rpc, content, requestId)).toEqual({ accepted: true })
      if (mode === 'claim') {
        await expect.poll(() => first.host.messages.some(m => m.boundary === 'claimed-before-user-message'), { timeout: limit }).toBe(true)
      }
      await first.host.flush(sessionId)
      const before = await history(first.rpc, sessionId)
      const inserted = before.flatMap(e => e.type === 'agent/inbox/spliced' ? e.data.inserted : [])
        .filter(m => m.source.kind === 'user' && 'rpcId' in m.source && m.source.rpcId === requestId)
      expect(inserted).toHaveLength(1)
      const message = inserted[0]!
      let ends = before
      const witness = async () => (await readFile(join(world, 'writes.ndjson'), 'utf8')).trimEnd().split('\n').map(s => JSON.parse(s))
      let raw: { path: string, prior: Buffer, lines: Buffer[] } | undefined
      let compressed: { path: string, prior: Buffer, frame: Buffer, middle: number[] } | undefined
      if (mode === 'claim') {
        const last = before.at(-1)!
        expect(last).toMatchObject({ type: 'agent/inbox/spliced', data: { target: 'next-turn', removedCount: 1, inserted: [] } })
        expect(last.data).not.toHaveProperty('outcome')
      } else {
        expect((await state(first.rpc)).queue).toMatchObject([{ id: message.id, placement: 'queued' }])
        if (padding) {
          // Two ordinary Web queue edits carry the original message content and leave both queues unchanged.
          for (let i = 0; i < 2; i++) {
            expect(await first.rpc('session/updateQueue', { sessionId, itemId: message.id,
              action: { kind: 'edit', content: message.content } })).toEqual({ accepted: true })
          }
        }
        expect(await first.rpc('session/updateQueue', { sessionId, itemId: message.id, action: { kind: 'steer' } })).toEqual({ accepted: true })
        if (interruptedTransaction) {
          // Stop just before or just after SQLite executes the first frame INSERT.
          await expect.poll(async () => (await witness().catch(() => [])).map(r => r.op), { timeout: limit }).toEqual([mode === 'sqlite-before' ? 'before-remove' : 'remove'])
          await first.host.waitForCrash()
        } else {
          await first.host.flush(sessionId)
          ends = await history(first.rpc, sessionId)
          expect(ends.slice(0, before.length)).toEqual(before)
          const appended = ends.slice(before.length)
          expect(appended).toHaveLength((padding ? 2 : 0) + (patched ? 1 : 2))
          const pair = appended.slice(patched ? -1 : -2)
          if (patched) {
            expect(pair[0]).toMatchObject({ type: 'agent/inbox/moved', data: { from: 0, to: 0, message } })
          } else {
            expect(pair[0]).toMatchObject({ type: 'agent/inbox/spliced', data: { target: 'next-turn', outcome: 'canceled', removedCount: 1, inserted: [] } })
            expect(pair[1]).toMatchObject({ type: 'agent/inbox/spliced', seq: pair[0]!.seq + 1, data: { target: 'next-step', inserted: [message] } })
          }
          const writes = await witness()
          if (backend === 'sqlite') {
            expect(writes).toEqual([{ op: 'remove', seq: pair[0]!.seq },
              ...(patched ? [] : [{ op: 'insert', seq: pair[1]!.seq, type: pair[1]!.type, target: 'next-step' }]), { op: 'commit' }])
          } else if (zstd) {
            const batch = writes.at(-1)
            expect(batch.path.endsWith('.jsonl.zstd')).toBe(true)
            const frame = Buffer.from(batch.frame, 'base64')
            const image = await readFile(batch.path)
            const prior = image.subarray(0, image.length - frame.length)
            expect(image.subarray(prior.length)).toEqual(frame)
            const scan = await scanAppend(prior, frame, before, ends, message.id)
            await appendFile(process.env.DSH_ZSTD_REPORT!, JSON.stringify({ mode, ...scan.summary }) + '\n')
            if (padding && !patched) expect(scan.middle.length).toBeGreaterThan(0)
            else expect(scan.middle).toEqual([])
            compressed = { path: batch.path, prior, frame, middle: scan.middle }
          } else {
            const batches = writes.filter(row => row.content.trimEnd().split('\n').some((s: string) => JSON.parse(s).seq === pair[0]!.seq))
            expect(batches).toHaveLength(1)
            const batch = batches[0]
            const lines = batch.content.trimEnd().split('\n')
            expect(lines.map((s: string) => JSON.parse(s))).toEqual(pair)
            const complete = await readFile(batch.path)
            const boundary = complete.length - Buffer.byteLength(batch.content)
            expect(complete.subarray(boundary)).toEqual(Buffer.from(batch.content))
            raw = { path: batch.path, prior: complete.subarray(0, boundary), lines: lines.map((s: string) => Buffer.from(s + '\n')) }
          }
        }
      }
      if (process.env.DSH_SESSION_DUMP && !interruptedTransaction) {
        // The crash-prefix sweep replays every record prefix of this durable log.
        await appendFile(process.env.DSH_SESSION_DUMP, JSON.stringify({ source: 'steer:' + mode, sessionId, events: ends }) + '\n')
      }
      if (!interruptedTransaction) await first.host.crash()
      const snapshot = join(base, 'flushed')
      await rename(world, snapshot)
      const cuts = compressed ? [...compressed.middle.map(() => 'B'), 'C'] : mode === 'jsonl' ? ['A', 'B', 'C'] : [mode]
      for (const [index, cut] of cuts.entries()) {
        await cp(snapshot, world, { recursive: true })
        let prefix = ends
        if (raw) {
          const n = cut === 'C' ? raw.lines.length : cut === 'B' && !patched ? 1 : 0
          prefix = ends.slice(0, before.length + n)
          // With the atomic format, B cuts through the move rather than between two records.
          const partial = cut === 'B' && patched ? Math.floor(raw.lines[0]!.length / 2) : 1
          await writeFile(raw.path, Buffer.concat([raw.prior, ...raw.lines.slice(0, n),
            ...(n < raw.lines.length ? [raw.lines[n]!.subarray(0, partial)] : [])]))
        }
        const end = compressed ? (compressed.middle[index] ?? compressed.frame.length) : undefined
        if (compressed && end !== undefined) {
          await writeFile(compressed.path, Buffer.concat([compressed.prior, compressed.frame.subarray(0, end)]))
          if (cut === 'B') prefix = ends.slice(0, -1)
        }
        const { rpc, host } = await start(false)
        const cold = await history(rpc, sessionId)
        expect(cold.slice(0, prefix.length)).toEqual(prefix)
        expect(cold.slice(prefix.length).map(e => e.type)).toEqual([
          ...(mode === 'claim' && patched ? ['agent/inbox/spliced'] : []),
          ...(mode === 'claim' ? [] : ['step/end']), 'turn/end'])
        expect(cold.at(-1)).toMatchObject({ type: 'turn/end', data: { reason: { kind: 'interrupted' } } })
        const admissions = (rows: SessionEvent[]) => rows.filter(e => e.type === 'user/message' && e.data.id === message.id)
        expect(admissions(cold)).toHaveLength(0)
        const beforeRetry = llm.calls.length
        const receipt = await submit(rpc, content, requestId)
        expect(receipt).toEqual({ accepted: true })
        await host.flush(sessionId)
        const retried = await history(rpc, sessionId)
        if (raw) {
          const image = await readFile(raw.path, 'utf8')
          expect(image.endsWith('\n')).toBe(true)
          expect(image.trimEnd().split('\n').slice(1).map(s => JSON.parse(s))).toEqual(retried)
        }
        expect(retried.slice(0, cold.length)).toEqual(cold)
        expect(retried.slice(cold.length).map(e => e.type)).toEqual(['session/end-seed'])
        expect(llm.calls).toHaveLength(beforeRetry)
        const placement = !patched && (cut === 'B' || mode === 'claim') ? null :
          cut === 'C' || mode === 'sqlite-commit' ? 'steering' : 'queued'
        const queue = (await state(rpc)).queue
        if (placement) {
          expect(queue).toHaveLength(1)
          expect(queue![0]).toMatchObject({ id: message.id, rpcId: requestId, placement, content: message.content })
        } else expect(queue).toEqual([])
        // Check both lanes before retry using the production inbox projection as well.
        const lanes = cold.reduce(inboxProjectionDefinition.apply, inboxProjectionDefinition.init())
        expect(lanes['next-turn'].map(m => m.id)).toEqual(placement === 'queued' ? [message.id] : [])
        expect(lanes['next-step'].map(m => m.id)).toEqual(placement === 'steering' ? [message.id] : [])
        expect(await submit(rpc, wake, randomUUID())).toEqual({ accepted: true })
        await expect.poll(() => llm.calls.slice(beforeRetry).flat(), { timeout: limit }).toContain(wake)
        await expect.poll(async () => (await state(rpc)).running, { timeout: limit }).toBe(false)
        const calls = llm.calls.slice(beforeRetry)
        const priorUsers = mode === 'claim' ? [] : [lead]
        const delivered = [...priorUsers, content]
        const modelRequests = placement === 'queued' ? [delivered, [...delivered, wake]]
          : placement === 'steering' ? [[...delivered, wake]] : [[...priorUsers, wake]]
        expect(calls).toEqual(modelRequests)
        expect(admissions(await history(rpc, sessionId))).toHaveLength(placement ? 1 : 0)
        const users = cold.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'user'
          ? e.data.content.flatMap(block => block.type === 'text' ? [block.text] : []) : [])
        expect(users).toEqual(mode === 'claim' ? [] : [lead])
        const requeued = retried.slice(cold.length).some(e => e.type === 'agent/inbox/spliced'
          && e.data.inserted.some(m => m.id === message.id))
        await appendFile(process.env.DSH_STEER_REPORT!, JSON.stringify({
          baseline: patched ? 'patched' : 'original', cut, mode, end, requestId, messageId: message.id,
          nextTurn: lanes['next-turn'].map(m => m.id), nextStep: lanes['next-step'].map(m => m.id),
          users, retry: receipt, requeued, modelRequests: calls,
        }) + '\n')
        await host.close()
        await rm(world, { recursive: true })
      }
    } catch (error) {
      throw new Error(String(error) + '\n' + hosts.at(-1)?.log().slice(-3500), { cause: error })
    } finally {
      await Promise.all(hosts.map(h => h.close()))
      await llm.close()
      await rm(base, { recursive: true, force: true })
    }
  }, 600_000)
}
