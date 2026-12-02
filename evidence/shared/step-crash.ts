import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { basename, dirname, join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { expandTurnProcesses, newEnglishPage, revealNavigationDrawer } from '../support.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

/** Lean judge of a unit whose evidence folder is `unit` (evidence/<topic>/<unit>). */
const judgeOf = (unit: string, number: number) =>
  join(unit, '../../../lean/properties', basename(dirname(unit)), basename(unit), `.lake/build/bin/unit${number}-judge`)

const probe = 'unit32_probe'
const wait = 18000

interface ProviderScript {
  id: string
  firstArg: string
  secondArg: string
  firstValue: string
  firstTool: string
  secondTool: string
}

async function model(script: ProviderScript, prompt: string) {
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
      if (results.length) expect(JSON.stringify(results[0].content)).toContain(script.firstValue)
      const label = results.length ? script.secondArg : script.firstArg
      const frames = [
        { type: 'message_start', message: { id: randomUUID(), usage: { input_tokens: 10, output_tokens: 0 } } },
        { type: 'content_block_start', index: 0, content_block: { type: 'tool_use', id: script.id, name: results.length ? script.secondTool : script.firstTool, input: {} } },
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
  const markers = text.match(/RESULT_[A-Z]+|Its outcome is unknown|before the Harness recorded it as started/gu) ?? []
  return [...new Set(markers.map(s => {
    if (s === 'Its outcome is unknown') return 'unknown'
    if (s === 'before the Harness recorded it as started') return 'notStarted'
    return s
  }))]
}

export function inspect(events: SessionEvent[]) {
  const declarations = events.flatMap(e => e.type === 'assistant/message' ? e.data.message.content.flatMap(block =>
    block.type === 'tool-call' ? [{ seq: e.seq, turn: e.data.turn, step: e.data.step, id: block.id,
      name: block.name, arg: JSON.parse(block.arguments).label }] : []) : [])
  const calls = events.flatMap(e => e.type === 'tool/call' ? [{
    seq: e.seq, turn: e.data.turn, step: e.data.step, id: e.data.callId, name: e.data.name,
    arg: JSON.parse(e.data.arguments).label,
  }] : [])
  const results = events.flatMap(e => e.type === 'tool/result' ? [{
    seq: e.seq, turn: e.data.turn, step: e.data.step, sources: e.sourceEventSeqs ?? [],
    payload: { id: e.data.message.toolCallId, failed: !!e.data.message.isError, values: values(JSON.stringify(e.data.message.content)) },
  }] : [])
  const terminal = events.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : [])
  const errorCodes = events.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code ?? ''] : [])
  return { declarations, calls, results, terminal, errorCodes }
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

export async function cards(page: Page, count = 2, strict = true) {
  const groups = page.locator('[data-turn-process]:visible, [data-process-activity]:visible')
  await page.locator('[data-chat-call-id]:visible, [data-turn-process]:visible, [data-process-activity]:visible').first().waitFor()
  if (await groups.count()) await expandTurnProcesses(page)
  const rows = page.locator('[data-chat-flow]:visible [data-chat-call-id]:visible')
  const shown = expect.poll(() => rows.count(), { timeout: wait }).toBe(count)
  await (strict ? shown : shown.catch(() => {}))
  const observed = []
  for (const row of await rows.all()) {
    const toggle = row.locator('[aria-expanded]').first()
    if (await toggle.count() && await toggle.getAttribute('aria-expanded') === 'false') await toggle.click()
    const body = await row.innerText()
    const args = [...new Set(body.match(/ARG_[A-Z]+/gu) ?? [])]
    const meta = await row.evaluate(el => ({
      turn: Number(el.closest('[data-chat-turn]')?.getAttribute('data-chat-turn')),
      id: el.getAttribute('data-chat-call-id'), name: el.querySelector('[data-tool]')?.getAttribute('data-tool'),
      state: el.querySelector('[data-state]')?.getAttribute('data-state'),
    }))
    observed.push({ ...meta, args, values: values(body) })
  }
  return observed
}

/** The model variant to predict with: the original by default, `fixed` on the fork's checkout. */
export function modelVariant() {
  return process.env.SMH_MODEL_VARIANT ? [process.env.SMH_MODEL_VARIANT] : []
}

export function judge(unit: string, number: number, id: string, output: object, reason?: string) {
  const answer = execFileSync(judgeOf(unit, number), { encoding: 'utf8',
    input: JSON.stringify({ id: 1, input: id, output }) + '\n', timeout: 3000 })
  expect(JSON.parse(answer), JSON.stringify(output)).toMatchObject(reason ? { verdict: 'reject', reason } : { verdict: 'accept' })
}

export interface StepScript extends ProviderScript {
  secondStarted: boolean
}

interface Scenario {
  number: number
  unit: string
  boundary: 'returned-RESULT_FRESH' | 'declared-before-start'
  executed: string[]
  predictionBinary?: string
  firstTool?: string
  visitPagedTranscript?(page: Page, sessionId: string, open: () => Promise<void>, journal: SessionEvent[], script: StepScript): Promise<void>
  checkPrefix(before: ReturnType<typeof inspect>): void
  checkRepair(before: ReturnType<typeof inspect>, tail: SessionEvent[]): void
}

export async function runStepCrash(scenario: Scenario) {
  const { number, unit, boundary, executed } = scenario
  const id = `u${number}-reused`
  const script = { id, firstTool: scenario.firstTool ?? probe, secondTool: probe, firstArg: 'ARG_ALPHA',
    secondArg: 'ARG_FRESH', firstValue: 'RESULT_ALPHA', secondStarted: boundary === 'returned-RESULT_FRESH' }
  const predictionBinary = scenario.predictionBinary ?? judgeOf(unit, number)
  const prediction = JSON.parse(execFileSync(predictionBinary, ['--cold-cards', ...modelVariant()], {
    encoding: 'utf8', input: JSON.stringify({ id: 1, input: script }) + '\n',
  })).output
  const ops = ['barrier','kill','coldRead','adopt','refresh','kill','coldRead']
  const frames = JSON.parse(execFileSync(predictionBinary, ['--restart-steps'], {
    input: JSON.stringify({id: 0, input: {script, ops}}) + '\n', encoding: 'utf8',
  })).output
  const prompt = `U${number} run two steps`
  const world = await realpath(await mkdtemp(join(tmpdir(), `dsh-u${number}-`)))
  const workspace = join(world, 'workspace')
  const sessions = join(world, 'sessions')
  const effects = join(world, 'effects')
  const provider = await model(script, prompt)
  const hosts: RealHost[] = []
  let browser: Browser | undefined
  try {
    await mkdir(workspace)
    await writeFile(effects, '')
    await copyFile(join(unit, '../../recovery/unit32-call-restart/probe.mjs'), join(world, 'probe.mjs'))
    await copyFile(join(unit, '../../recovery/unit21-host-crash-recovery/crash-barrier.mjs'), join(world, 'flush.mjs'))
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
    - id: step-recovery-flush
      name: ./flush.mjs
    - id: step-recovery-probe
      name: ./probe.mjs
    - id: step-recovery-barrier
      name: ./barrier.mjs
`)
    async function boot(park: boolean) {
      const host = launchWebHost(world, provider.url, overlay, {
        [`DSH_UNIT${number}_PARK`]: park ? '1' : '0', DSH_UNIT32_EFFECTS: effects, DSH_UNIT21_CHECKPOINT: 'none',
        DSH_STEP_FIRST_TOOL: scenario.firstTool ?? '',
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
      type: 'checkpoint', boundary, sessionId,
    })
    const readEffects = async (): Promise<[number,string,string][]> =>
      (await readFile(effects, 'utf8')).trim().split('\n').filter(Boolean).map(s => JSON.parse(s))
    const original = executed.map(arg => [first.host.pid,id,arg])
    expect(await readEffects()).toEqual(original)
    const disk = await physicalLog(sessions, sessionId)
    let frame = 0
    async function check(op: string, view: SessionEvent[]) {
      expect(op).toBe(ops[frame])
      const physical = inspect(await physicalLog(sessions, sessionId))
      const displayed = inspect(view)
      const writes = await readEffects()
      expect(writes.every(([pid, call]) => pid === first.host.pid && call === id)).toBe(true)
      expect({durable: physical.errorCodes, view: displayed.errorCodes, ends: displayed.terminal,
        effects: writes.map(([, ,arg]) => arg), requests: provider.requests}).toEqual(frames[frame++])
    }
    await check('barrier', disk)
    const before = inspect(disk)
    scenario.checkPrefix(before)
    expect(before.terminal).toEqual([])
    expect(before.results.map(r => [r.sources,r.payload.values])).toEqual([[[before.calls[0].seq],['RESULT_ALPHA']]])
    expect(provider.requests).toEqual([[],[id]])
    await first.host.crash()
    expect(await physicalLog(sessions, sessionId)).toEqual(disk)
    await check('kill', await physicalLog(sessions, sessionId))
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
    scenario.checkRepair(before, tail)
    await check('coldRead', passive)
    const cold = inspect(passive)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch({ executablePath: process.env[`DSH_UNIT${number}_CHROMIUM`] ?? (existsSync(chrome) ? chrome : undefined) })
    const page = await newEnglishPage(browser)
    page.setDefaultTimeout(wait)
    const open = () => openTranscript(page, second.url, workspaceId, sessionId)
    if (scenario.visitPagedTranscript) await scenario.visitPagedTranscript(page, sessionId, open, passive, script)
    else await open()
    const coldCards = await cards(page, prediction.length)
    // Reusing the original request adopts the session for writing without scheduling new work.
    expect(await second.rpc('session/prompt', request)).toEqual({ accepted: true })
    await second.host.flush(sessionId)
    const repaired = await physicalLog(sessions, sessionId)
    expect(repaired.slice(0,passive.length)).toEqual(passive)
    expect(repaired.slice(passive.length).map(e => e.type)).toEqual(['session/end-seed'])
    expect(await second.rpc('session/state', { sessionId })).toMatchObject({ running: false })
    await check('adopt', await history(second.rpc))
    await page.reload()
    const refreshed = await cards(page, prediction.length)
    for (const rows of [coldCards, refreshed]) {
      expect(rows.map(({args, ...card}) => [card, args])).toEqual(prediction)
    }
    await check('refresh', await history(second.rpc))
    await page.context().close()
    await second.host.crash()
    await check('kill', await physicalLog(sessions, sessionId))
    const third = await boot(false)
    expect([first.host.pid,second.host.pid]).not.toContain(third.host.pid)
    expect(await history(third.rpc)).toEqual(repaired)
    expect(await physicalLog(sessions, sessionId)).toEqual(repaired)
    expect(await third.rpc('session/state', { sessionId })).toMatchObject({ active: false })
    await check('coldRead', await history(third.rpc))
    expect(frame).toBe(ops.length)
    const finalEffects = await readEffects()
    expect(finalEffects).toEqual(original)
    expect(provider.requests).toEqual([[],[id]])
    expect(provider.errors).toEqual([])
    return {
      declarations: before.declarations, calls: before.calls, lastSeq: disk.at(-1)!.seq, before: before.results,
      cold: cold.results, errorCodes: cold.errorCodes, terminal: cold.terminal, cards: coldCards, refreshed,
      oldEffects: finalEffects.filter(([pid]) => pid === first.host.pid).map(([, ,arg]) => arg),
      newEffects: finalEffects.filter(([pid]) => pid !== first.host.pid).map(([, ,arg]) => arg),
    }
  } catch (error) {
    throw new Error(`${String(error)}\n${provider.errors.join('\n')}\n${hosts.at(-1)?.log().slice(-1800)}`, { cause: error })
  } finally {
    try { await browser?.close() } finally {
      try { await Promise.all(hosts.map(h => h.close())) } finally {
        try { await provider.close() } finally { await rm(world, { recursive: true, force: true }) }
      }
    }
  }
}

/** Every shown tool card, with the same fields as `cards`. It waits up to the timeout for
 * `count` cards, then reports whatever is shown (the original merges reused call IDs). */
export function shownCards(page: Page, count = 2) {
  return cards(page, count, false)
}

/**
 * The same crash, cold read, adoption and second restart as `runStepCrash`, observed
 * rather than asserted: nothing here consults the model or checks a rule. Host processes
 * are reported as `first`, `second` and `third`; sequence relations are kept as event
 * positions so the observation does not depend on absolute numbers.
 */
export async function observeStepCrash(scenario: Omit<Scenario, 'checkPrefix' | 'checkRepair' | 'executed'>) {
  const { number, unit, boundary } = scenario
  const id = `u${number}-reused`
  const script = { id, firstTool: scenario.firstTool ?? probe, secondTool: probe, firstArg: 'ARG_ALPHA',
    secondArg: 'ARG_FRESH', firstValue: 'RESULT_ALPHA', secondStarted: boundary === 'returned-RESULT_FRESH' }
  const prompt = `U${number} run two steps`
  const world = await realpath(await mkdtemp(join(tmpdir(), `dsh-u${number}-`)))
  const workspace = join(world, 'workspace')
  const sessions = join(world, 'sessions')
  const effects = join(world, 'effects')
  const provider = await model(script, prompt)
  const hosts: RealHost[] = []
  let browser: Browser | undefined
  try {
    await mkdir(workspace)
    await writeFile(effects, '')
    await copyFile(join(unit, '../../recovery/unit32-call-restart/probe.mjs'), join(world, 'probe.mjs'))
    await copyFile(join(unit, '../../recovery/unit21-host-crash-recovery/crash-barrier.mjs'), join(world, 'flush.mjs'))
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
    - id: step-recovery-flush
      name: ./flush.mjs
    - id: step-recovery-probe
      name: ./probe.mjs
    - id: step-recovery-barrier
      name: ./barrier.mjs
`)
    async function boot(park: boolean) {
      const host = launchWebHost(world, provider.url, overlay, {
        [`DSH_UNIT${number}_PARK`]: park ? '1' : '0', DSH_UNIT32_EFFECTS: effects, DSH_UNIT21_CHECKPOINT: 'none',
        DSH_STEP_FIRST_TOOL: scenario.firstTool ?? '',
      })
      hosts.push(host)
      const url = await host.ready
      return { host, url, rpc: await authenticate(url) }
    }
    const same = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b)
    const first = await boot(true)
    const pid = (n: number) => ['first', 'second', 'third'][hosts.findIndex(h => h.pid === n)] ?? 'other'
    const { workspace: { workspaceId } } = await first.rpc<{workspace: { workspaceId: string } }>('workspace/create', { path: workspace })
    const { sessionId } = await first.rpc<{sessionId: string}>('session/create', { workspaceId })
    const request = { sessionId, requestId: randomUUID(), mode: 'queue', content: [{ type: 'text', text: prompt }] }
    const accepted = await first.rpc('session/prompt', request)
    await expect.poll(() => first.host.messages, { timeout: wait }).toContainEqual({
      type: 'checkpoint', boundary, sessionId,
    })
    const readEffects = async () => (await readFile(effects, 'utf8')).trim().split('\n').filter(Boolean)
      .map(s => JSON.parse(s) as [number, string, string]).map(([n, call, arg]) => [pid(n), call, arg])
    const disk = await physicalLog(sessions, sessionId)
    const frames: unknown[] = []
    async function check(op: string, view: SessionEvent[]) {
      const physical = inspect(await physicalLog(sessions, sessionId))
      const displayed = inspect(view)
      frames.push({ op, durable: physical.errorCodes, view: displayed.errorCodes, ends: displayed.terminal,
        effects: (await readEffects()).map(([, , arg]) => arg), requests: [...provider.requests] })
    }
    await check('barrier', disk)
    const barrierEffects = await readEffects()
    await first.host.crash()
    const crashPreserved = same(await physicalLog(sessions, sessionId), disk)
    await check('kill', await physicalLog(sessions, sessionId))
    const second = await boot(false)
    async function history(rpc: typeof first.rpc) {
      const data = await rpc<{records: {type: string; event: SessionEvent}[]; hasMore: boolean}>('session/events',
        { address: { kind: 'session', sessionId }, maxMessages: 80 })
      return { complete: !data.hasMore && data.records.every(r => r.type === 'event'), events: data.records.map(r => r.event) }
    }
    const passiveRead = await history(second.rpc)
    const passive = passiveRead.events
    const readLeftDisk = same(await physicalLog(sessions, sessionId), disk)
    const tail = passive.slice(disk.length)
    const before = inspect(disk)
    // A source names the call it answers, by the call's position among the recorded calls.
    const callOf = (seq: number) => before.calls.findIndex(c => c.seq === seq)
    const repair = tail.map(e => ({ type: e.type,
      ...e.type === 'tool/result' ? { sources: (e.sourceEventSeqs ?? []).map(callOf), turn: e.data.turn, step: e.data.step,
        code: e.data.error?.code ?? null, id: e.data.message.toolCallId } : {},
      ...e.type === 'turn/end' ? { reason: e.data.reason.kind } : {} }))
    await check('coldRead', passive)
    const cold = inspect(passive)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch({ executablePath: process.env[`DSH_UNIT${number}_CHROMIUM`] ?? (existsSync(chrome) ? chrome : undefined) })
    const page = await newEnglishPage(browser)
    page.setDefaultTimeout(wait)
    const open = () => openTranscript(page, second.url, workspaceId, sessionId)
    if (scenario.visitPagedTranscript) await scenario.visitPagedTranscript(page, sessionId, open, passive, script)
    else await open()
    const coldCards = await shownCards(page)
    // Reusing the original request adopts the session for writing without scheduling new work.
    const adoptAccepted = await second.rpc('session/prompt', request)
    await second.host.flush(sessionId)
    const repaired = await physicalLog(sessions, sessionId)
    const adopt = { accepted: adoptAccepted, prefixKept: same(repaired.slice(0, passive.length), passive),
      appended: repaired.slice(passive.length).map(e => e.type),
      running: (await second.rpc<{ running: boolean }>('session/state', { sessionId })).running }
    await check('adopt', (await history(second.rpc)).events)
    await page.reload()
    const refreshed = await shownCards(page)
    await check('refresh', (await history(second.rpc)).events)
    await page.context().close()
    await second.host.crash()
    await check('kill', await physicalLog(sessions, sessionId))
    const third = await boot(false)
    const thirdRead = await history(third.rpc)
    const reopened = { newProcess: new Set(hosts.map(h => h.pid)).size === 3, served: same(thirdRead.events, repaired),
      disk: same(await physicalLog(sessions, sessionId), repaired),
      active: (await third.rpc<{ active: boolean }>('session/state', { sessionId })).active }
    await check('coldRead', thirdRead.events)
    const strip = <T extends { seq: number }>(rows: T[]) => rows.map(({ seq: _seq, ...rest }) => rest)
    const results = (rows: ReturnType<typeof inspect>['results']) => rows.map(({ seq, sources, ...rest }) =>
      ({ ...rest, recorded: disk.some(e => e.seq === seq), sources: sources.map(callOf) }))
    return {
      accepted, frames, barrierEffects, crashPreserved, newProcess: second.host.pid !== first.host.pid,
      passiveComplete: passiveRead.complete, readLeftDisk, prefixKept: same(passive.slice(0, disk.length), disk), repair,
      declarations: strip(before.declarations), calls: strip(before.calls), before: results(before.results),
      cold: results(cold.results),
      errorCodes: cold.errorCodes, terminal: cold.terminal, cards: coldCards, refreshed, adopt, reopened,
      finalEffects: await readEffects(), requests: provider.requests, providerErrors: provider.errors,
    }
  } catch (error) {
    throw new Error(`${String(error)}\n${provider.errors.join('\n')}\n${hosts.at(-1)?.log().slice(-1800)}`, { cause: error })
  } finally {
    try { await browser?.close() } finally {
      try { await Promise.all(hosts.map(h => h.close())) } finally {
        try { await provider.close() } finally { await rm(world, { recursive: true, force: true }) }
      }
    }
  }
}
