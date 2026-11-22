import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { expandTurnProcesses, newEnglishPage, revealNavigationDrawer } from '../support.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

const id = 'u33-reused'
const probe = 'unit32_probe'
const prompt = 'U33 run two steps'
const unit = process.env.DSH_UNIT33_DIR!
const wait = 18000

async function model() {
  const requests: string[][] = []
  const errors: string[] = []
  const server = createServer(async (req, res) => {
    try {
      if (req.method !== 'POST' || !req.url?.endsWith('/messages')) { res.writeHead(404).end(); return }
      let body = ''
      for await (const part of req) body += part
      const data = JSON.parse(body)
      const blocks = data.messages.flatMap((m: { content: unknown[] }) => m.content)
      expect(blocks).toContainEqual(expect.objectContaining({ type: 'text', text: prompt }))
      const results = blocks.filter((b: { type: string }) => b.type === 'tool_result')
      requests.push(results.map((b: { tool_use_id: string }) => b.tool_use_id))
      if (results.length) expect(JSON.stringify(results[0].content)).toContain('RESULT_ALPHA')
      const label = results.length ? 'ARG_FRESH' : 'ARG_ALPHA'
      const frames = [
        { type: 'message_start', message: { id: randomUUID(), usage: { input_tokens: 10, output_tokens: 0 } } },
        { type: 'content_block_start', index: 0, content_block: { type: 'tool_use', id, name: probe, input: {} } },
        { type: 'content_block_delta', index: 0, delta: { type: 'input_json_delta', partial_json: JSON.stringify({ label }) } },
        { type: 'content_block_stop', index: 0 },
        { type: 'message_delta', delta: { stop_reason: 'tool_use' }, usage: { output_tokens: 8 } },
        { type: 'message_stop' },
      ]
      res.writeHead(200, { 'content-type': 'text/event-stream' }).end(frames.map(f => 'data: ' + JSON.stringify(f) + '\n\n').join(''))
    } catch (e) { errors.push(String(e)); res.writeHead(500).end() }
  })
  await new Promise<void>((resolve,reject) => { server.once('error', reject); server.listen(0, '127.0.0.1', resolve) })
  const addr = server.address()
  if (!addr || typeof addr === 'string') throw new Error('Missing local model address')
  return { requests, errors, url: 'http://127.0.0.1:' + addr.port, async close() {
    const ended = new Promise<void>(resolve => server.close(() => resolve()))
    server.closeAllConnections()
    await ended
  } }
}

// Only canonical result markers and the explicit recovery wording count as a displayed value.
function values(text: string) {
  return [...new Set((text.match(/RESULT_[A-Z]+|Its outcome is unknown/gu) ?? []).map(s =>
    s === 'Its outcome is unknown' ? 'unknown' : s))]
}

function inspect(events: SessionEvent[]) {
  const calls = events.flatMap(e => e.type === 'tool/call' ? [{
    seq: e.seq, turn: e.data.turn, step: e.data.step, id: e.data.callId, name: e.data.name,
    arg: JSON.parse(e.data.arguments).label,
  }] : [])
  const results = events.flatMap(e => e.type === 'tool/result' ? [{
    seq: e.seq, turn: e.data.turn, step: e.data.step, sources: e.sourceEventSeqs ?? [],
    payload: { id: e.data.message.toolCallId, failed: !!e.data.message.isError, values: values(JSON.stringify(e.data.message.content)) },
  }] : [])
  const terminal = events.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : [])
  return { calls, results, terminal }
}

async function openTranscript(page: Page, url: string, workspaceId: string, sessionId: string) {
  await page.goto(url)
  await page.waitForSelector('[class*="frame"]')
  const notice = page.getByRole('dialog', { name: 'Preview Notice' })
  // This is the first browser to visit this fresh DSH_HOME.
  await notice.getByRole('button', { name: 'Continue' }).click({ timeout: wait })
  await revealNavigationDrawer(page, 'en')
  const group = page.locator(`[data-row-key="workspace:${workspaceId}"]`)
  const row = page.locator(`[data-row-key="session:${sessionId}"]`)
  await expect.poll(async () => {
    if (await row.isVisible()) return true
    if (await group.isVisible() && await group.getAttribute('aria-expanded') === 'false') await group.click()
    return row.isVisible()
  }, { timeout: wait }).toBe(true)
  await row.click()
}

async function cards(page: Page) {
  await expandTurnProcesses(page)
  const rows = page.locator('[data-chat-flow]:visible [data-chat-call-id]:visible')
  await expect.poll(() => rows.count(), { timeout: wait }).toBe(2)
  const observed = []
  for (const [index,row] of (await rows.all()).entries()) {
    const toggle = row.locator('[aria-expanded]').first()
    if (await toggle.getAttribute('aria-expanded') === 'false') await toggle.click()
    const body = await row.innerText()
    expect([...new Set(body.match(/ARG_[A-Z]+/gu) ?? [])]).toEqual([['ARG_ALPHA','ARG_FRESH'][index]])
    const meta = await row.evaluate(el => ({
      turn: Number(el.closest('[data-chat-turn]')?.getAttribute('data-chat-turn')),
      id: el.getAttribute('data-chat-call-id'), name: el.querySelector('[data-tool]')?.getAttribute('data-tool'),
      state: el.querySelector('[data-state]')?.getAttribute('data-state'),
    }))
    observed.push({ ...meta, values: values(body) })
  }
  return observed
}

function judge(output: object, reason?: string) {
  const answer = execFileSync(join(unit, 'lean/.lake/build/bin/unit33-judge'), { encoding: 'utf8',
    input: JSON.stringify({ id: 1, input: id, output }) + '\n', timeout: 3000 })
  expect(JSON.parse(answer), JSON.stringify(output)).toMatchObject(reason ? { verdict: 'reject', reason } : { verdict: 'accept' })
}

it('recovers the interrupted occurrence of a reused call ID without replay', async () => {
  const world = await realpath(await mkdtemp(join(tmpdir(), 'dsh-u33-')))
  const workspace = join(world, 'workspace')
  const sessions = join(world, 'sessions')
  const effects = join(world, 'effects')
  const provider = await model()
  const hosts: RealHost[] = []
  let browser: Browser | undefined
  try {
    await mkdir(workspace)
    await writeFile(effects, '')
    await copyFile(join(unit, '../unit32-call-restart/probe.mjs'), join(world, 'probe.mjs'))
    await copyFile(join(unit, '../unit21-host-crash-recovery/crash-barrier.mjs'), join(world, 'flush.mjs'))
    await copyFile(join(unit, 'barrier.mjs'), join(world, 'barrier.mjs'))
    const overlay = join(world, 'local.yml')
    await writeFile(overlay, `- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(sessions)}
    compression: none
- id: session-log-deepseek
  config:
    enabled: false
- id: session-title-llm
  disabled: true
- id: workspace-controller
  config:
    documentsDirectory: ${JSON.stringify(join(world, 'Documents'))}
- insert:
    - id: unit33-flush
      name: ./flush.mjs
    - id: unit33-probe
      name: ./probe.mjs
    - id: unit33-barrier
      name: ./barrier.mjs
`)
    async function boot(park: boolean) {
      const host = launchWebHost(world, provider.url, overlay, {
        DSH_UNIT33_PARK: park ? '1' : '0', DSH_UNIT32_EFFECTS: effects, DSH_UNIT21_CHECKPOINT: 'none',
      })
      hosts.push(host)
      const url = await host.ready
      return { host, url, rpc: await authenticate(url) }
    }
    const first = await boot(true)
    const { workspace: { workspaceId } } = await first.rpc<{workspace: { workspaceId: string } }>('workspace/create', { path: workspace })
    const { sessionId } = await first.rpc<{sessionId: string}>('session/create', { workspaceId })
    const request = { sessionId, requestId: randomUUID(), mode: 'queue', content: [{ type: 'text', text: prompt }] }
    expect(await first.rpc('session/prompt', request)).toEqual({ accepted: true })
    await expect.poll(() => first.host.messages, { timeout: wait }).toContainEqual({
      type: 'checkpoint', boundary: 'returned-RESULT_FRESH', sessionId,
    })
    const readEffects = async (): Promise<[number,string,string][]> =>
      (await readFile(effects, 'utf8')).trim().split('\n').filter(Boolean).map(s => JSON.parse(s))
    const original = [[first.host.pid,id,'ARG_ALPHA'],[first.host.pid,id,'ARG_FRESH']]
    expect(await readEffects()).toEqual(original)
    const disk = await physicalLog(sessions, sessionId)
    const before = inspect(disk)
    expect(before.calls.map(c => [c.id,c.arg])).toEqual([[id,'ARG_ALPHA'],[id,'ARG_FRESH']])
    expect(before.terminal).toEqual([])
    expect(before.results.map(r => [r.sources,r.payload.values])).toEqual([[[before.calls[0].seq],['RESULT_ALPHA']]])
    expect(provider.requests).toEqual([[],[id]])
    await first.host.crash()
    expect(await physicalLog(sessions, sessionId)).toEqual(disk)
    const second = await boot(false)
    expect(second.host.pid).not.toBe(first.host.pid)
    async function history(rpc: typeof first.rpc) {
      const data = await rpc<{records: {type: string; event: SessionEvent}[]; hasMore: boolean}>('session/events',
        { address: { kind: 'session', sessionId }, maxMessages: 80 })
      expect(data.hasMore).toBe(false)
      expect(data.records.every(r => r.type === 'event')).toBe(true)
      return data.records.map(r => r.event)
    }
    const passive = await history(second.rpc)
    expect(await physicalLog(sessions, sessionId)).toEqual(disk)
    expect(passive.slice(0,disk.length)).toEqual(disk)
    const tail = passive.slice(disk.length)
    expect(tail.map(e => e.type)).toEqual(['tool/result','step/end','turn/end'])
    expect(tail[0]).toMatchObject({ sourceEventSeqs: [before.calls[1].seq], data: {
      turn: before.calls[1].turn, step: before.calls[1].step, error: { code: 'TOOL_OUTCOME_UNKNOWN' },
    } })
    const cold = inspect(passive)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch({ executablePath: process.env.DSH_UNIT33_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined) })
    const page = await newEnglishPage(browser)
    page.setDefaultTimeout(wait)
    await openTranscript(page, second.url, workspaceId, sessionId)
    const coldCards = await cards(page)
    // Reusing the original request adopts the session for writing without scheduling new work.
    expect(await second.rpc('session/prompt', request)).toEqual({ accepted: true })
    await second.host.flush(sessionId)
    const repaired = await physicalLog(sessions, sessionId)
    expect(repaired.slice(0,passive.length)).toEqual(passive)
    expect(repaired.slice(passive.length).map(e => e.type)).toEqual(['session/end-seed'])
    expect(await second.rpc('session/state', { sessionId })).toMatchObject({ running: false })
    await page.reload()
    const refreshed = await cards(page)
    await page.context().close()
    await second.host.crash()
    const third = await boot(false)
    expect([first.host.pid,second.host.pid]).not.toContain(third.host.pid)
    expect(await history(third.rpc)).toEqual(repaired)
    expect(await physicalLog(sessions, sessionId)).toEqual(repaired)
    expect(await third.rpc('session/state', { sessionId })).toMatchObject({ active: false })
    const finalEffects = await readEffects()
    const output = { calls: before.calls, lastSeq: disk.at(-1)!.seq, before: before.results, cold: cold.results,
      terminal: cold.terminal, cards: coldCards, refreshed, newEffects: finalEffects.filter(([pid]) => pid !== first.host.pid).map(([, ,arg]) => arg) }
    judge(output)
    judge({ ...output, cold: cold.results.slice(0,1) }, 'wrong repaired history')
    judge({ ...output, cold: [cold.results[0], { ...cold.results[1], sources: [before.calls[0].seq] }] }, 'wrong repaired history')
    judge({ ...output, cold: [cold.results[0], { ...cold.results[1], payload: { id, failed: false, values: ['RESULT_FRESH'] } }] }, 'wrong repaired history')
    judge({ ...output, cards: [{ ...coldCards[0], values: ['unknown'] },coldCards[1]] }, 'wrong restored cards')
    judge({ ...output, refreshed: refreshed.toReversed() }, 'wrong restored cards')
    judge({ ...output, newEffects: ['ARG_FRESH'] }, 'tool replayed')
    expect(finalEffects).toEqual(original)
    expect(provider.requests).toEqual([[],[id]])
    expect(provider.errors).toEqual([])
  } catch (error) {
    throw new Error(`${String(error)}\n${provider.errors.join('\n')}\n${hosts.at(-1)?.log().slice(-1800)}`, { cause: error })
  } finally {
    try { await browser?.close() } finally {
      try { await Promise.all(hosts.map(h => h.close())) } finally {
        try { await provider.close() } finally { await rm(world, { recursive: true, force: true }) }
      }
    }
  }
}, 120000)
