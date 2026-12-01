import { execFileSync } from 'node:child_process'
import { pathToFileURL } from 'node:url'
import { existsSync } from 'node:fs'
import { glob, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { zstdDecompressSync } from 'node:zlib'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { expandAssistantStream, LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import { defineTool } from '@deepseek-ai/dsh-tools'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, expandTurnProcesses, newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const probe = 'unit31_probe'
const done = 'Both fixture calls have settled.'
const args = ['ARG_ALPHA', 'ARG_BETA'] as const
type Arg = typeof args[number]
type Layout = 'forward' | 'reverse' | 'steps'
const firstId = brandString<ToolCallId>('unit31-first')
const prefixId = brandString<ToolCallId>('unit31-prefix')
const secondId = brandString<ToolCallId>('unit31-second')
const limit = 16_000

function markers(text: string) { return text.match(/RESULT_ALPHA|RESULT_BETA/gu) ?? [] }
type Content = readonly { type: string; text?: string }[]
function payload(id: string, content: Content, failed: boolean) {
  return { id, failed, values: markers(content.map(block => block.text ?? '').join('\n')) }
}

class Adapter extends LlmAdapter {
  onDeclaration?: (id: string) => void
  readonly inputs: ReturnType<typeof payload>[][] = []
  constructor(readonly reuse: boolean, readonly layout: Layout, readonly prefix: boolean) { super() }
  id(arg: Arg) { return arg === args[0] || this.reuse ? firstId : secondId }
  override async listModels(provider: string) { return [{ provider, id: 'fixture', name: 'fixture' }] }
  override async resolveModel(provider: string, id: string) { return { provider, id, name: id, contextWindow: 128_000 } }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const step = this.inputs.length
    this.inputs.push(options.messages.filter(m => m.role === 'tool').map(m => payload(m.toolCallId, m.content, !!m.isError)))
    const requested = this.layout === 'steps' ? args.slice(step, step + 1) : step === 0 ? args : []
    if (requested.length) {
      expect(options.tools?.some(t => t.name === probe)).toBe(true)
      const batch = requested.map(arg => ({ arg, id: this.id(arg) }))
      if (this.prefix) batch.unshift({ arg: args[0], id: prefixId })
      else if (!baseline && this.reuse && this.layout === 'reverse') batch.splice(1, 0, { arg: args[0], id: prefixId })
      for (const [index, { arg, id }] of batch.entries()) {
        const raw = JSON.stringify({ label: arg })
        yield { type: 'block-start', index, blockType: 'tool-call' }
        yield { type: 'tool-call-delta', index, id, name: probe, argumentsDelta: raw }
        yield { type: 'block-end', index, block: { type: 'tool-call', id, name: probe, arguments: raw } }
        this.onDeclaration?.(id)
      }
      yield { type: 'finish', reason: { kind: 'tool-calls' } }
    } else {
      yield { type: 'block-start', index: 0, blockType: 'text' }
      yield { type: 'text-delta', index: 0, text: done }
      yield { type: 'block-end', index: 0, block: { type: 'text', text: done } }
      yield { type: 'finish', reason: { kind: 'stop' } }
    }
  }
}

async function readCards(page: Page) {
  await expandTurnProcesses(page)
  const rows = page.locator('[data-chat-flow]:visible [data-chat-call-id]:visible')
  const cards = []
  for (const row of await rows.all()) {
    const toggle = row.locator('[aria-expanded]').first()
    if (await toggle.count() && await toggle.getAttribute('aria-expanded') === 'false') await toggle.click()
    const details = await row.evaluate(el => ({
      turn: Number(el.closest('[data-chat-turn]')?.getAttribute('data-chat-turn')),
      id: el.getAttribute('data-chat-call-id'),
      name: el.querySelector('[data-tool]')?.getAttribute('data-tool'),
      state: el.querySelector('[data-state]')?.getAttribute('data-state'),
    }))
    const body = await row.innerText()
    if (!baseline) expect([...new Set(body.match(/ARG_ALPHA|ARG_BETA/gu) ?? [])]).toEqual([args[cards.length]])
    cards.push({ ...details, values: [...new Set(markers(body))] })
  }
  return cards
}

function check(input: object, output: object, reason?: string, rejection = false) {
  const result = execFileSync(process.env.DSH_SAME_TURN_LEAN!, rejection ? ['--rejection'] : [], {
    input: JSON.stringify({ id: 1, input, output }) + '\n', encoding: 'utf8', timeout: 3000,
  })
  expect(JSON.parse(result), JSON.stringify(output)).toMatchObject(reason ? { verdict: 'reject', reason } : { verdict: 'accept' })
}

const baseline = process.env.DSH_UNIT31_BASELINE === '1'
// An smh run records the five layouts whose model stimulus is the same on both versions;
// the fixed version's extra prefix calls and the model-judge checks run only outside it.
const observing = process.env.SMH_MODE !== undefined || process.env.SMH_FLAG === '--observe'
type Case = { layout: Layout; reuse: boolean; prefix: boolean }
const smhCases: Case[] = [{ layout: 'forward', reuse: false }, { layout: 'forward', reuse: true },
  { layout: 'reverse', reuse: false }, { layout: 'steps', reuse: false }, { layout: 'steps', reuse: true }]
  .map(c => ({ ...c, layout: c.layout as Layout, prefix: false }))
const inputs = ((requestedInputs() as Omit<Case, 'prefix'>[] | undefined) ?? smhCases).map(c => ({ ...c, prefix: false }))
const otherCases: Case[] = [{ layout: 'reverse', reuse: true, prefix: false },
  ...baseline ? [] : [{ layout: 'forward' as const, reuse: true, prefix: true }]]

async function observeBatch({ layout, reuse, prefix }: Case) {
  const strict = !baseline || process.env.DSH_UNIT31_STRICT === '1'
  const dir = await mkdtemp(join(tmpdir(), 'dsh-unit31-'))
  const gates = new Map(args.map(arg => [arg, Promise.withResolvers<void>()]))
  const tokens = new Map<symbol, Arg>()
  const starts: Arg[] = []
  const finishes: Arg[] = []
  const hooks: ReturnType<typeof payload>[] = []
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let session: SessionId | undefined
  try {
    const overlay = join(dir, 'model.yml')
    await writeFile(overlay, '- id: agent-default-model\n  config:\n    provider: unit31\n    model: fixture\n')
    host = await launchWebScaffold({ extraOverlayPath: overlay, agentPresets: { default: 'standard' } })
    const h = host
    const adapter = new Adapter(reuse, layout, prefix)
    const live: SessionEvent[] = []
    const prepares: string[] = []
    const rejected = !baseline && reuse && layout !== 'steps'
    const ids = prefix ? [prefixId, firstId, firstId] : layout === 'reverse' ? [firstId, prefixId, firstId] : [firstId, firstId]
    const streamed: string[] = []
    const observed: object[] = []
    function capture(log: readonly SessionEvent[]) {
      observed.push({
        streamed: [...streamed], prepares: [...prepares], bodies: starts.map(arg => adapter.id(arg)),
        advertised: log.flatMap(e => e.type === 'assistant/message' ? e.data.message.content.flatMap(b => b.type === 'tool-call' ? [b.id] : []) : []),
        attempts: log.flatMap(e => e.type === 'assistant/attempt' ? [expandAssistantStream(e.data.stream)
          .flatMap(({chunk}) => chunk.type === 'block-end' && chunk.block.type === 'tool-call' ? [chunk.block.id] : [])] : []),
        results: log.flatMap(e => e.type === 'tool/result' ? [e.data.message.toolCallId] : []),
        ends: log.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind === 'error' ? e.data.reason.error.code : e.data.reason.kind] : []),
      })
    }
    if (rejected) adapter.onDeclaration = id => { streamed.push(id); capture(live) }
    h.ctx.on('session/event', (_session, event) => {
      live.push(event)
      if (rejected && (event.type === 'assistant/attempt' || event.type === 'turn/end')) capture(live)
    })
    h.ctx.effect(() => h.ctx.llm.registerAdapter(['unit31'], adapter), 'same-turn identity fixture')
    h.ctx.on('tools/pre-execute', async (exec, next) => {
      if (exec.name === probe) prepares.push(exec.callId)
      return next()
    })
    h.ctx.tools.register(defineTool({
      name: probe, description: 'Return a distinct fixture outcome for each label.',
      parameters: { label: { type: 'string', required: true } }, isConcurrencySafe: () => true,
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: String(value) }] },
      async execute({ label }, exec) {
        const arg = args.find(item => item === label)
        if (!arg || tokens.has(exec.token)) throw new Error('unexpected invocation identity')
        expect(exec.callId).toBe(adapter.id(arg))
        tokens.set(exec.token, arg)
        starts.push(arg)
        await gates.get(arg)!.promise
        finishes.push(arg)
        if (arg === args[1]) throw new Error('RESULT_BETA')
        return 'RESULT_ALPHA'
      },
    }))
    h.ctx.on('tools/result', (exec, result) => {
      if (exec.name !== probe) return
      expect(tokens.get(exec.token)).toBe((exec.arguments as { label: string }).label)
      hooks.push(payload(exec.callId, result.content, !!result.isError))
    })
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch({ executablePath: process.env.DSH_SAME_TURN_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined) })
    const page = await newEnglishPage(browser)
    await page.goto(h.authenticatedUrl)
    await connectFreshWorkspace(page, h.workspaceCwd)
    const receipt = page.waitForResponse('**/api/session/prompt', { timeout: limit })
    const settled = h.whenTurnSettled(60_000)
    void settled.catch(() => {})
    const composer = page.locator('[data-composer-input]').first()
    await composer.fill('Run both fixture calls in this turn.')
    await composer.press('Enter')
    const response = await receipt
    expect(await response.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
    session = response.request().postDataJSON().payload.args.request.sessionId as SessionId
    if (rejected) {
      // Release both gates so even an accidentally dispatched call can finish
      // and fail the assertions without deadlocking the test.
      for (const gate of gates.values()) gate.resolve()
      expect(await settled).toBe(session)
      expect(adapter.inputs).toEqual([[]])
      const failed = page.getByRole('status').filter({ hasText: 'This turn failed' })
      const cards: number[] = []
      for (const reload of [false, true]) {
        if (reload) await page.reload()
        await failed.waitFor({ timeout: limit })
        cards.push(await page.locator('[data-chat-call-id]:visible').count())
      }
      const disk = await readPersistedEvents(h, session)
      const relevant = (e: SessionEvent) => ['assistant/attempt','assistant/message','tool/call','tool/result','turn/end'].includes(e.type)
      expect(disk.filter(relevant)).toEqual(live.filter(relevant))
      const ended = disk.filter(e => e.type === 'turn/end')
      expect(ended.map(e => e.data.reason)).toMatchObject([
        { kind: 'error', error: { code: 'INVALID_RESPONSE', message: 'Duplicate tool call ID in one batch: unit31-first' } },
      ])
      expect(disk.filter(e => e.type === 'assistant/message')).toHaveLength(0)
      const attempts = disk.filter(e => e.type === 'assistant/attempt').map(e =>
        expandAssistantStream(e.data.stream).flatMap(({ chunk }) =>
          chunk.type === 'block-end' && chunk.block.type === 'tool-call' ? [chunk.block.id] : []))
      capture(disk)
      const end = ended[0]!.data.reason
      const out = {
        attempts,
        advertised: disk.filter(e => e.type === 'assistant/message').flatMap(e =>
          e.data.message.content.flatMap(b => b.type === 'tool-call' ? [b.id] : [])),
        dispatched: disk.filter(e => e.type === 'tool/call').map(e => e.data.callId),
        results: disk.filter(e => e.type === 'tool/result').map(e => e.data.message.toolCallId),
        terminal: end.kind === 'error' ? end.error.code : end.kind, readable: true,
      }
      if (!observing) {
        check(ids, out, undefined, true)
        check(ids, { ...out, dispatched: [ids[0]] }, 'rejected batch reached history or execution', true)
        check(ids, { ...out, readable: false }, 'rejection not durably readable', true)
      }
      expect(hooks).toEqual([])
      return { rejected: true, frames: observed, ...out, cards }
    }
    await expect.poll(() => starts.slice(), { timeout: limit }).toEqual(layout === 'steps' ? [args[0]] : [...args])
    const order = layout === 'reverse' ? [args[1], args[0]] : [...args]
    gates.get(order[0]!)!.resolve()
    await expect.poll(() => finishes.slice(), { timeout: limit }).toEqual(order.slice(0, 1))
    await expect.poll(() => starts.slice(), { timeout: limit }).toEqual([...args])
    gates.get(order[1]!)!.resolve()
    expect(await settled).toBe(session)
    expect(finishes).toEqual(order)
    expect(tokens.size).toBe(2)
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    const shown = await readCards(page)
    await page.reload()
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    const reloaded = await readCards(page)
    // One ephemeral Host and one session. Compare physical rows with the observed
    // append stream, even when the normal reader rejects the overall history.
    const files = await Array.fromAsync(glob(`*/${session}/session.v4.jsonl.zstd`, { cwd: h.persistenceRoot }))
    expect(files).toHaveLength(1)
    const raw = zstdDecompressSync(await readFile(join(h.persistenceRoot, files[0]!))).toString('utf8')
    const rows = raw.trimEnd().split('\n').map(line => JSON.parse(line))
    expect(rows[0]).toMatchObject({ type: 'session', id: session, version: 4 })
    const relevant = (e: { type: string }) => ['tool/call','tool/result','turn/end','assistant/message'].includes(e.type)
    const events = live.filter(relevant)
    // Multiple source links can be range encoded in v4, but the tool records
    // under test must each have exactly one. Assistant rows are checked by seq.
    const comparable = (e: SessionEvent) => e.type === 'assistant/message'
      ? { type: e.type, seq: e.seq, content: e.data.message.content } : e
    expect(rows.filter(relevant).map(comparable)).toEqual(events.map(comparable))
    const invalidBatch = reuse && layout !== 'steps'
    let readable = true
    try {
      const decoded = await readPersistedEvents(h, session)
      expect(decoded.filter(relevant)).toEqual(events)
    } catch (error) {
      if (!invalidBatch || !(error instanceof Error) || error.name !== 'SessionPersistenceCorruptionError'
          || !error.message.includes('assistant/message repeats advertised tool call unit31-first')) throw error
      readable = false
    }
    if (!observing && !baseline) expect(readable).toBe(true)
    else if (!observing && !strict) expect(readable).toBe(!invalidBatch)
    expect(events.filter(e => e.type === 'turn/end').map(e => e.data.reason.kind)).toEqual(['completed'])
    const calls = events.filter(e => e.type === 'tool/call').map(({ seq, data }) => ({
      seq, turn: data.turn, step: data.step, id: data.callId, name: data.name, arg: JSON.parse(data.arguments).label,
    }))
    const audit = events.filter(e => e.type === 'tool/result').map(({ seq, data, sourceEventSeqs }) => ({
      seq, turn: data.turn, step: data.step, sources: sourceEventSeqs ?? [],
      payload: payload(data.message.toolCallId, data.message.content, !!data.message.isError),
    }))
    const model = adapter.inputs.at(-1)!
    expect(adapter.inputs.slice(0, -1)).toEqual(layout === 'steps' ? [[], model.slice(0, 1)] : [[]])
    expect(hooks).toEqual(model)
    const actions = events.flatMap<{ advertise: boolean; id: string }>(e => {
      if (e.type === 'tool/result') return [{ advertise: false, id: e.data.message.toolCallId }]
      if (e.type !== 'assistant/message') return []
      return e.data.message.content.flatMap(b => b.type === 'tool-call' ? [{ advertise: true, id: b.id }] : [])
    })
    const out = { calls, audit, model, shown, reloaded, readable, actions }
    // Turns and steps relative to the first call; each result by the index of the call it cites.
    const base = calls[0]!
    const relative = { turn: (turn: number) => turn - base.turn, step: (step: number) => step - base.step }
    const observation = {
      rejected: false,
      calls: calls.map(c => ({ turn: relative.turn(c.turn), step: relative.step(c.step), id: c.id, name: c.name, arg: c.arg })),
      audit: audit.map(r => ({ turn: relative.turn(r.turn), step: relative.step(r.step),
        source: r.sources.length === 1 ? calls.findIndex(c => c.seq === r.sources[0]) : -1, payload: r.payload })),
      ordered: calls.every((c, i) => i === 0 || calls[i - 1]!.seq < c.seq) && audit.every((r, i) =>
        (i === 0 || audit[i - 1]!.seq < r.seq) && (calls[i] === undefined || calls[i]!.seq < r.seq)),
      model, readable, actions,
      shown: shown.map(c => ({ ...c, turn: c.turn - base.turn })),
      reloaded: reloaded.map(c => ({ ...c, turn: c.turn - base.turn })),
    }
    if (observing) return observation
    const input = { reuse, splitSteps: layout === 'steps', surface: 'runtime' }
    check(input, out)
    if (!strict) check({ ...input, surface: 'formatRule' }, out)
    check({ ...input, surface: 'readback' }, out, !strict && !readable ? 'durable history unreadable' : undefined)
    for (const surface of ['live', 'reload'] as const) {
      check({ ...input, surface }, out, !strict && reuse ? (surface === 'live' ? 'live cards' : 'reloaded cards') : undefined)
    }
    const expected = calls.map((call, i) => ({
      turn: call.turn, id: call.id, name: call.name, state: i === 0 ? 'ok' : 'error', values: model[i]!.values,
    }))
    if (!strict && reuse) {
      expect(shown, JSON.stringify(out)).toHaveLength(1)
      expect(shown[0]).toEqual({ turn: calls[0]!.turn, id: firstId, name: layout === 'steps' ? probe : '', state: 'error', values: ['RESULT_BETA'] })
      expect(reloaded).toEqual(shown)
    }
    const valid = { ...out, shown: expected, reloaded: expected }
    check({ ...input, surface: 'live' }, valid)
    check({ ...input, surface: 'reload' }, valid)
    check(input, { ...valid, audit: [audit[0], { ...audit[1], sources: [calls[0]!.seq] }] }, 'durable result attribution')
    check(input, { ...valid, model: model.toReversed() }, 'model result attribution')
    if (!strict) check({ ...input, surface: 'formatRule' }, { ...valid, readable: !readable }, 'v4 outstanding call IDs')
    check({ ...input, surface: 'live' }, { ...valid, shown: expected.slice(1) }, 'live cards')
    check({ ...input, surface: 'reload' }, { ...valid, reloaded: expected.toReversed() }, 'reloaded cards')
    return observation
  } finally {
    for (const gate of gates.values()) gate.resolve()
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(dir, { recursive: true, force: true }) }
    }
  }
}

it.each(inputs)('$layout, duplicate ID=$reuse', input => {
  const binary = process.env.DSH_SAME_TURN_LEAN
  if (!binary) throw new Error('Run this suite through evidence/agents/unit31-same-turn-calls/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeBatch)
}, 75_000)

it.skipIf(observing).each(otherCases)('$layout, duplicate ID=$reuse, unique prefix=$prefix', async input => {
  await observeBatch(input)
}, 75_000)
