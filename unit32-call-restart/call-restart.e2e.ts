import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import { expandAssistantStream } from '@deepseek-ai/dsh-llm'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { expandTurnProcesses, newEnglishPage, revealNavigationDrawer } from '../support.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

const wait = 18_000
const probe = 'unit32_probe'
const shared = 'u32-reused'
const prompts = { rejected: 'U32 reject duplicate batch', split: 'U32 run split steps', fresh: 'U32 continue after restart' } as const
const done = 'U32 finished the requested turn.'
type Scenario = 'rejected' | 'split'

function wire(blocks: string[]) {
  const frames: object[] = [{ type: 'message_start', message: { id: randomUUID(), usage: { input_tokens: 10, output_tokens: 0 } } }]
  if (blocks.length === 0) {
    frames.push({ type: 'content_block_start', index: 0, content_block: { type: 'text', text: done } },
      { type: 'content_block_stop', index: 0 })
  }
  for (const [index, label] of blocks.entries()) {
    frames.push({ type: 'content_block_start', index, content_block: { type: 'tool_use', id: shared, name: probe, input: {} } },
      { type: 'content_block_delta', index, delta: { type: 'input_json_delta', partial_json: JSON.stringify({ label }) } },
      { type: 'content_block_stop', index })
  }
  frames.push({ type: 'message_delta', delta: { stop_reason: blocks.length ? 'tool_use' : 'end_turn' }, usage: { output_tokens: 8 } },
    { type: 'message_stop' })
  return frames.map(frame => 'data: ' + JSON.stringify(frame) + '\n\n').join('')
}

async function startProvider() {
  let generation = 1
  const requests: { generation: number; prompt: string; results: string[] }[] = []
  const errors: string[] = []
  const server = createServer(async (req, res) => {
    try {
      if (req.method !== 'POST' || !req.url?.endsWith('/messages')) { res.writeHead(404).end(); return }
      let body = ''
      for await (const part of req) body += String(part)
      const parsed = JSON.parse(body) as { tools?: { name: string }[]; messages: { content: {
        type: string; text?: string; tool_use_id?: string; content?: unknown
      }[] }[] }
      const calls: string[] = []
      if (parsed.tools?.some(t => t.name === probe)) {
        const blocks = parsed.messages.flatMap(m => m.content)
        const promptIndex = blocks.findLastIndex(b => b.type === 'text' && Object.values(prompts).some(p => p === b.text))
        const prompt = blocks[promptIndex]?.text
        if (!prompt) throw new Error('Missing fixture prompt')
        if (prompt === prompts.fresh) {
          const old = blocks.slice(0, promptIndex)
          expect(old.filter(b => b.type === 'text' && b.text === prompts.rejected)).toHaveLength(1)
          expect(old.filter(b => b.type === 'tool_use' || b.type === 'tool_result')).toEqual([])
        }
        const results = blocks.slice(promptIndex + 1).filter(b => b.type === 'tool_result')
        expect(results.every(b => b.tool_use_id === shared)).toBe(true)
        const values = results.flatMap(b => JSON.stringify(b.content).match(/RESULT_(?:ALPHA|BETA|FRESH)/gu) ?? [])
        requests.push({ generation, prompt, results: values })
        if (prompt === prompts.rejected) calls.push('ARG_ALPHA','ARG_BETA')
        else if (prompt === prompts.split && !results.length) calls.push('ARG_ALPHA')
        else if (prompt === prompts.split && results.length === 1) calls.push('ARG_BETA')
        else if (prompt === prompts.fresh && !results.length) calls.push('ARG_FRESH')
      }
      res.writeHead(200, { 'content-type': 'text/event-stream' }).end(wire(calls))
    } catch (e) { errors.push(String(e)); res.destroy() }
  })
  await new Promise<void>((resolve,reject) => { server.once('error', reject); server.listen(0, '127.0.0.1', resolve) })
  const addr = server.address()
  if (!addr || typeof addr === 'string') throw new Error('Local provider did not bind')
  return { url: `http://127.0.0.1:${addr.port}`, requests, errors,
    restarted() { generation = 2 },
    async close() {
      const stopped = new Promise<void>((resolve,reject) => server.close(e => e ? reject(e) : resolve()))
      server.closeAllConnections()
      await stopped
    },
  }
}

const markers = (s: string) => s.match(/RESULT_(?:ALPHA|BETA|FRESH)/gu) ?? []
function turns(es: readonly SessionEvent[]) {
  return es.flatMap(e => {
    if (e.type !== 'turn/end') return []
    const n = e.data.turn
    return [{ number: n, terminal: e.data.reason.kind === 'error' ? e.data.reason.error.code : e.data.reason.kind,
      attempts: es.flatMap(x => x.type === 'assistant/attempt' && x.data.turn === n
        ? [expandAssistantStream(x.data.stream).flatMap(({ chunk }) =>
          chunk.type === 'block-end' && chunk.block.type === 'tool-call' ? [chunk.block.id] : [])] : []),
      calls: es.flatMap(x => x.type === 'tool/call' && x.data.turn === n
        ? [{ seq: x.seq, turn: n, step: x.data.step, id: x.data.callId, name: x.data.name, arg: JSON.parse(x.data.arguments).label }] : []),
      results: es.flatMap(x => x.type === 'tool/result' && x.data.turn === n
        ? [{ seq: x.seq, turn: n, step: x.data.step, sources: x.sourceEventSeqs ?? [],
          payload: { id: x.data.message.toolCallId, failed: !!x.data.message.isError, values: markers(JSON.stringify(x.data.message.content)) } }] : []),
    }]
  })
}

async function cards(page: Page, expectedArgs: string[]) {
  if (expectedArgs.length) await expandTurnProcesses(page)
  const rows = page.locator('[data-chat-flow]:visible [data-chat-call-id]:visible')
  expect(await rows.count()).toBe(expectedArgs.length)
  const observed = []
  for (const [i, row] of (await rows.all()).entries()) {
    const toggle = row.locator('[aria-expanded]').first()
    if (await toggle.getAttribute('aria-expanded') === 'false') await toggle.click()
    const body = await row.innerText()
    expect([...new Set(body.match(/ARG_(?:ALPHA|BETA|FRESH)/gu) ?? [])]).toEqual([expectedArgs[i]])
    const fields = await row.evaluate(el => ({
      turn: Number(el.closest('[data-chat-turn]')?.getAttribute('data-chat-turn')),
      id: el.getAttribute('data-chat-call-id'), name: el.querySelector('[data-tool]')?.getAttribute('data-tool'),
      state: el.querySelector('[data-state]')?.getAttribute('data-state'),
    }))
    observed.push({ ...fields, values: [...new Set(markers(body))] })
  }
  return observed
}

async function select(page: Page, workspaceId: string, sessionId: string) {
  await revealNavigationDrawer(page, 'en')
  const group = page.locator(`[data-row-key="workspace:${workspaceId}"]`)
  const item = page.locator(`[data-row-key="session:${sessionId}"]`)
  await group.waitFor({ timeout: wait })
  await expect.poll(async () => {
    if (await item.isVisible()) return true
    if (await group.getAttribute('aria-expanded') === 'false') await group.click()
    return item.isVisible()
  }, { timeout: wait }).toBe(true)
  await item.click()
  await expect.poll(() => item.getAttribute('aria-selected')).toBe('true')
}

function judge(scenario: Scenario, output: object, reason?: string) {
  const raw = execFileSync(process.env.DSH_UNIT32_JUDGE!, { encoding: 'utf8',
    input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', timeout: 3000 })
  expect(JSON.parse(raw), JSON.stringify(output)).toMatchObject(reason ? { verdict: 'reject', reason } : { verdict: 'accept' })
}

it.each(['rejected','split'] as const)('%s survives a fresh Host and browser context', async scenario => {
  const plan = JSON.parse(execFileSync(process.env.DSH_UNIT32_JUDGE!, ['--cards'], {
    input: JSON.stringify({id: 1, input: scenario}) + '\n', encoding: 'utf8',
  })).output
  const world = await realpath(await mkdtemp(join(tmpdir(), 'dsh-unit32-')))
  const workspace = join(world, 'workspace')
  const sessions = join(world, 'sessions')
  const effectsFile = join(world, 'effects')
  const provider = await startProvider()
  const hosts: RealHost[] = []
  let browser: Browser | undefined
  let stage = 'boot'
  try {
    await mkdir(workspace)
    await writeFile(effectsFile, '')
    await copyFile(process.env.DSH_FLUSH_FIXTURE!, join(world, 'flush.mjs'))
    await copyFile(process.env.DSH_UNIT32_PROBE!, join(world, 'probe.mjs'))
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
    - id: unit32-flush
      name: ./flush.mjs
    - id: unit32-probe
      name: ./probe.mjs
`)
    async function boot() {
      const host = launchWebHost(world, provider.url, overlay, { DSH_UNIT21_CHECKPOINT: 'none', DSH_UNIT32_EFFECTS: effectsFile })
      hosts.push(host)
      const url = await host.ready
      return { host, url, rpc: await authenticate(url) }
    }
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const engine = browser = await chromium.launch({ executablePath: process.env.DSH_UNIT32_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined) })
    async function open(url: string, first: boolean) {
      const page = await newEnglishPage(engine)
      await page.goto(url)
      await page.waitForSelector('[class*="frame"]', { timeout: wait })
      if (first) await page.getByRole('dialog', { name: 'Preview Notice' }).getByRole('button', { name: 'Continue' }).click({ timeout: wait })
      return page
    }
    const first = await boot()
    const warm = await open(first.url, true)
    const { workspace: { workspaceId } } = await first.rpc<{ workspace: { workspaceId: string } }>('workspace/create', { path: workspace })
    const { sessionId } = await first.rpc<{ sessionId: string }>('session/create', { workspaceId })
    async function history(rpc: typeof first.rpc) {
      const data = await rpc<{ records: { type: string; event: SessionEvent }[]; hasMore: boolean }>('session/events', {
        address: { kind: 'session', sessionId }, maxMessages: 80,
      })
      expect(data.hasMore).toBe(false)
      expect(data.records.every(x => x.type === 'event')).toBe(true)
      return data.records.map(x => x.event)
    }
    const requestId = randomUUID()
    expect(await first.rpc('session/prompt', { sessionId, requestId, mode: 'queue', content: [{ type: 'text', text: prompts[scenario] }] }))
      .toEqual({ accepted: true })
    stage = 'waiting for the first durable terminal turn'
    await select(warm, workspaceId, sessionId)
    const terminal = (p: Page) => scenario === 'rejected' ? p.getByRole('status').filter({ hasText: 'This turn failed' }) : p.getByText(done, { exact: true })
    await terminal(warm).waitFor({ timeout: wait })
    const args = scenario === 'split' ? ['ARG_ALPHA','ARG_BETA'] : []
    const warmCards = await cards(warm, args)
    await first.host.flush(sessionId)
    const disk = await physicalLog(sessions, sessionId)
    expect(await history(first.rpc)).toEqual(disk)
    const readEffects = async () => (await readFile(effectsFile, 'utf8')).trimEnd().split('\n').filter(Boolean).map(s => JSON.parse(s))
    const schedule = JSON.parse(execFileSync(process.env.DSH_UNIT32_JUDGE!, ['--restart'], {
      input: JSON.stringify({id:1,input:scenario}) + '\n', encoding:'utf8',
    })).output
    let frame = 0
    async function check(events: readonly SessionEvent[]) {
      expect({ends: turns(events).map(t => t.terminal), effects:(await readEffects()).map(row => row[2]),
        rounds:provider.requests.length}).toEqual(schedule[frame++])
    }
    await check(disk)
    const originalEffects = args.map(arg => [first.host.pid, shared, arg])
    expect(await readEffects()).toEqual(originalEffects)
    const preRequests = provider.requests.map(r => [r.generation, r.prompt, r.results])
    expect(preRequests).toEqual((scenario === 'rejected' ? [[]] : [[],['RESULT_ALPHA'],['RESULT_ALPHA','RESULT_BETA']])
      .map(values => [1,prompts[scenario],values]))

    stage = 'SIGKILL and passive reopen'
    await first.host.crash()
    await warm.context().close()
    expect(await physicalLog(sessions, sessionId)).toEqual(disk)
    await check(await physicalLog(sessions, sessionId))
    provider.restarted()
    const second = await boot()
    expect(second.host.pid).not.toBe(first.host.pid)
    const cold = await history(second.rpc)
    expect(cold).toEqual(disk)
    await check(cold)
    const right = await open(second.url, false)
    await select(right, workspaceId, sessionId)
    await terminal(right).waitFor({ timeout: wait })
    const coldCards = await cards(right, args)
    await check(await history(second.rpc))
    await right.reload()
    await terminal(right).waitFor({ timeout: wait })
    const refreshed = await cards(right, args)
    await check(await history(second.rpc))
    expect(await readEffects()).toEqual(originalEffects)
    expect(provider.requests).toHaveLength(preRequests.length)

    for (const observed of [warmCards, coldCards, refreshed]) expect(observed).toEqual(plan[0])
    const requestIds = [requestId]
    let finalCards = refreshed
    if (scenario === 'rejected') {
      stage = 'continuing in the recovered session'
      const receipt = right.waitForResponse('**/api/session/prompt', { timeout: wait })
      const input = right.locator('[data-composer-input]').first()
      await input.fill(prompts.fresh)
      await input.press('Enter')
      const response = await receipt
      const request = response.request().postDataJSON().payload.args.request
      expect(request.sessionId).toBe(sessionId)
      expect(request.requestId).toBeTruthy()
      expect(request.requestId).not.toBe(requestId)
      requestIds.push(request.requestId)
      expect(await response.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
      await right.getByText(done, { exact: true }).waitFor({ timeout: wait })
      await second.host.flush(sessionId)
      finalCards = await cards(right, ['ARG_FRESH'])
      expect(await readEffects()).toEqual([[second.host.pid, shared, 'ARG_FRESH']])
      expect(provider.requests.slice(preRequests.length)).toEqual([[],['RESULT_FRESH']].map(results =>
        ({ generation: 2, prompt: prompts.fresh, results })))
    }
    stage = 'checking final history and Lean projection'
    const final = await history(second.rpc)
    expect(final).toEqual(await physicalLog(sessions, sessionId))
    expect(final.slice(0, disk.length)).toEqual(disk)
    expect(final.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'user'
      ? [e.data.source.rpcId] : [])).toEqual(requestIds)
    if (scenario === 'rejected') await check(final)
    expect(frame).toBe(schedule.length)
    const out = { before: turns(disk), cold: turns(cold), after: turns(final), warmCards, coldCards, refreshed, finalCards }
    expect(finalCards).toEqual(plan[1])
    judge(scenario, out)
    judge(scenario, { ...out, cold: [] }, 'cold history changed')
    if (scenario === 'split') {
      judge(scenario, { ...out, coldCards: coldCards.slice(1) }, 'restored cards differ from audit')
      judge(scenario, { ...out, refreshed: refreshed.toReversed() }, 'restored cards differ from audit')
    } else {
      judge(scenario, { ...out, after: out.cold }, 'followup did not complete')
      judge(scenario, { ...out, finalCards: [] }, 'wrong final results')
    }
    expect(provider.errors).toEqual([])
  } catch (error) {
    throw new Error(`${stage}: ${String(error)}\n${hosts.at(-1)?.log().slice(-1800)}`, { cause: error })
  } finally {
    try { await browser?.close() } finally {
      try { await Promise.all(hosts.map(h => h.close())) } finally {
        try { await provider.close() } finally { await rm(world, { recursive: true, force: true }) }
      }
    }
  }
}, 120_000)
