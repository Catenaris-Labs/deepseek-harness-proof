import { existsSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-subagent'
import { defineTool } from '@deepseek-ai/dsh-tools'
import { launchWebScaffold, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, expandTurnProcesses, newEnglishPage, showSessionPanel } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

type Content = readonly { type: string; text?: string }[]
type Timing = 'draining' | 'settled'
const text = (content: Content) => content.map(b => b.text ?? '').join('\n')
const markers = (content: Content) => text(content).match(/OLD_LATE_VALUE|NEW_GOOD_VALUE/gu) ?? []
const seed = 'Set the parent history marker.'
const seedReply = 'Parent history ready.'
const start = 'Start the delegated task.'
const task = 'Run the original probe.'
const followup = 'Resume and run the next probe.'
const limit = 16_000
const reused = brandString<ToolCallId>('unit30-reused')
const distinct = brandString<ToolCallId>('unit30-distinct')
const delegationId = brandString<ToolCallId>('unit30-delegate')
const probe = 'rewake_probe'
type Notice = { sender: SessionId; reason: string | undefined; values: string[] }

function* toolCall(id: ToolCallId, name: string, args: object): Generator<StreamChunk> {
  const data = JSON.stringify(args)
  yield { type: 'block-start', index: 0, blockType: 'tool-call' }
  yield { type: 'tool-call-delta', index: 0, id, name, argumentsDelta: data }
  yield { type: 'block-end', index: 0, block: { type: 'tool-call', id, name, arguments: data } }
  yield { type: 'finish', reason: { kind: 'tool-calls' } }
}
function* reply(value: string): Generator<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text: value }
  yield { type: 'block-end', index: 0, block: { type: 'text', text: value } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

class WakeAdapter extends LlmAdapter {
  parent?: SessionId
  child?: SessionId
  notices: Notice[] = []
  modelValues: string[] = []
  requests: string[] = []
  /** Whether any child model request contained the cancelled invocation's late value. */
  oldValueSeen = false
  /** The new turn's tool result as the child model received it. */
  modelResults: { callId: string; isError: boolean }[] = []
  constructor(readonly providerKind: 'spawn' | 'fork', readonly reuse: boolean) { super() }
  override async listModels(provider: string) { return [{ provider, id: 'fixture', name: 'fixture' }] }
  override async resolveModel(provider: string, id: string) { return { provider, id, name: id, contextWindow: 128_000 } }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const session = options.sessionId
    if (!session) throw new Error('Model request has no session')
    const messages = options.messages
    const users = messages.filter(m => m.role === 'user')
    this.parent ??= session
    if (session === this.parent) {
      this.notices = users.flatMap(m => m.source.kind === 'subagent-settled'
        ? [{ sender: m.source.senderSessionId, reason: m.source.stopReason, values: markers(m.content) }] : [])
      if (!users.some(m => text(m.content) === start)) { yield* reply(seedReply); return }
      const ack = messages.find(m => m.role === 'tool' && m.toolCallId === delegationId)
      if (!ack) {
        const name = this.providerKind === 'spawn' ? 'subagent' : 'subagent_fork'
        expect(options.tools?.some(t => t.name === name)).toBe(true)
        yield* toolCall(delegationId, name, { name: 'worker', description: 'Wake test worker', prompt: task })
      } else {
        expect(ack.role === 'tool' && !ack.isError).toBe(true)
        yield* reply(this.notices.length ? 'Parent sees ' + this.notices.map(n => [n.reason, ...n.values].join(' ')).join(' / ') : 'Worker started.')
      }
      return
    }
    this.child ??= session
    expect(session).toBe(this.child)
    if (JSON.stringify(messages).includes('OLD_LATE_VALUE')) this.oldValueSeen = true
    const wakeIndex = messages.findLastIndex(m => m.role === 'user' && text(m.content).includes(followup))
    const own = wakeIndex < 0 ? messages : messages.slice(wakeIndex + 1)
    const results = own.filter(m => m.role === 'tool')
    if (results.length === 0) {
      const generation = wakeIndex < 0 ? 'old' : 'new'
      expect(options.tools?.some(t => t.name === probe)).toBe(true)
      this.requests.push(generation)
      yield* toolCall(generation === 'new' && !this.reuse ? distinct : reused, probe, { generation })
    } else {
      expect(wakeIndex).toBeGreaterThanOrEqual(0)
      expect(results).toHaveLength(1)
      const r = results[0]!
      this.modelResults.push({ callId: r.toolCallId, isError: !!r.isError })
      this.modelValues.push(...markers(r.content))
      yield* reply('Worker finished ' + text(r.content))
    }
  }
}

async function readLog(host: WebScaffold, id: SessionId) {
  const h = await host.ctx.sessionPersistence.open(id, 'read')
  try { return { header: h.header, own: (await h.read()).events.slice(Number(h.inheritedEventCount)) } }
  finally { await h.close() }
}
async function readCards(page: Page, offset: number) {
  await expandTurnProcesses(page)
  const rows = page.locator(`[data-chat-flow]:visible [data-tool="${probe}"]`)
  const cards = []
  for (const row of await rows.all()) {
    const toggle = row.locator('[aria-expanded]').first()
    if (await toggle.getAttribute('aria-expanded') === 'false') await toggle.click()
    const card = await row.evaluate(el => ({
      turn: Number(el.closest('[data-chat-turn]')?.getAttribute('data-chat-turn')),
      state: el.getAttribute('data-state'), id: el.closest('[data-chat-call-id]')?.getAttribute('data-chat-call-id'),
    }))
    const body = await row.innerText()
    cards.push({ ...card, turn: card.turn - offset, cancelled: /tool call aborted/i.test(body),
      values: body.match(/OLD_LATE_VALUE|NEW_GOOD_VALUE/gu) ?? [] })
  }
  return cards
}

// Observe one wake schedule end to end. Session IDs are reported as `parent` and `child`;
// child turns count from the child's first owned turn. Nothing here consults the model.
async function observe({ provider, timing, reuse }: { provider: 'spawn' | 'fork'; timing: Timing; reuse: boolean }) {
  const dir = await mkdtemp(join(tmpdir(), 'child-rewake-'))
  const drain = Promise.withResolvers<void>()
  const newBody = Promise.withResolvers<void>()
  const order: string[] = []
  const tokens = new Set<symbol>()
  const objects: object[] = []
  const returned: string[] = []
  const bodies: { generation: string; callId: string; ownAgent: boolean; abortedAtStart: boolean; abortedAtReturn: boolean }[] = []
  const adapter = new WakeAdapter(provider, reuse)
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  try {
    const overlay = join(dir, 'model.yml')
    await writeFile(overlay, '- id: agent-default-model\n  config:\n    provider: unit30\n    model: fixture\n')
    const h = await launchWebScaffold({ extraOverlayPath: overlay, agentPresets: { default: 'standard' } })
    host = h
    h.ctx.effect(() => h.ctx.llm.registerAdapter(['unit30'], adapter), 'wake fixture model')
    h.ctx.on('session/event', (s,e) => {
      if (s.id === adapter.child && e.type === 'turn/end' && e.data.reason.kind === 'aborted') order.push('oldEnd')
    })
    h.ctx.tools.register(defineTool({
      name: probe, description: 'Return a distinct value from each invocation.',
      parameters: { generation: { type: 'string', required: true } },
      output: { schema: { type: 'string' }, render: (_args,v) => [{ type: 'text', text: String(v) }] },
      async execute({ generation }, exec) {
        const body = { generation, callId: exec.callId, ownAgent: exec.agent?.id === adapter.child,
          abortedAtStart: exec.signal.aborted, abortedAtReturn: false }
        bodies.push(body)
        tokens.add(exec.token)
        objects.push(exec.agent!)
        if (generation === 'old') {
          exec.signal.addEventListener('abort', () => order.push('stop'), { once: true })
          await drain.promise
          body.abortedAtReturn = exec.signal.aborted
          order.push('oldReturn')
          returned.push('OLD_LATE_VALUE')
          return 'OLD_LATE_VALUE'
        }
        order.push('newStart')
        await newBody.promise
        body.abortedAtReturn = exec.signal.aborted
        order.push('newReturn')
        returned.push('NEW_GOOD_VALUE')
        return 'NEW_GOOD_VALUE'
      },
    }))
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_CHILD_REWAKE_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch({ executablePath })
    const page = await newEnglishPage(browser)
    await page.goto(h.authenticatedUrl)
    await connectFreshWorkspace(page, h.workspaceCwd)
    async function submit(value: string, isChild = false) {
      const url = isChild ? '**/api/subagents/prompt' : '**/api/session/prompt'
      const receipt = page.waitForResponse(url, { timeout: limit })
      const composer = page.locator('[data-composer-input]').first()
      await composer.fill(value)
      await composer.press('Enter')
      const r = await receipt
      expect((await r.json()).result.ok).toBe(true)
      const request = r.request().postDataJSON().payload.args.request
      return (isChild ? request.childSessionId : request.sessionId) as SessionId
    }
    const parent = await submit(seed)
    await page.getByText(seedReply, { exact: true }).waitFor({ timeout: limit })
    await h.ctx.agents.get(parent)!.whenIdle()
    expect(await submit(start)).toBe(parent)
    await page.getByText('Worker started.', { exact: true }).waitFor({ timeout: limit })
    await expect.poll(() => tokens.size, { timeout: limit }).toBe(1)
    const child = adapter.child!
    const who = (id: SessionId | undefined) => id === child ? 'child' : id === parent ? 'parent' : 'other'
    const symbolic = (notices: Notice[]) => notices.map(n => ({ ...n, sender: who(n.sender) }))
    let offset = 0
    const frames: unknown[] = []
    async function check() {
      for (const id of [child,parent]) {
        const live = h.ctx.agents.get(id)
        if (live) await h.ctx.sessions.flush(live.session)
      }
      const childRows = (await readLog(h,child)).own
      // Fork inherits the seed turn; compare occurrence positions in this child's own journal.
      const opening = childRows.find(e => e.type === 'turn/start')
      if (!opening || opening.type !== 'turn/start') throw new Error('Missing first owned turn')
      offset = opening.data.turn - 1
      const parentRows = (await readLog(h,parent)).own
      const notices = parentRows.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
        ? [{sender:who(e.data.source.senderSessionId), reason:e.data.source.stopReason, values:markers(e.data.content)}] : [])
      frames.push({calls:childRows.flatMap(e => e.type === 'tool/call' ? [[e.data.turn-offset,e.data.callId]] : []),
        results:childRows.flatMap(e => e.type === 'tool/result' ? [[e.data.turn-offset,e.data.message.toolCallId]] : []),
        returned: [...returned], notices})
    }
    await check()
    await (await showSessionPanel(page)).getByRole('treeitem', { name: /Wake test worker/i }).press('Enter')
    const stop = page.waitForResponse('**/api/subagents/interruptByUser', { timeout: limit })
    await page.getByRole('button', { name: 'Stop generating' }).click()
    const stopped = await stop
    const stopAccepted = who(stopped.request().postDataJSON().payload.args.childSessionId) === 'child'
      && (await stopped.json()).result.value.accepted === true
    const afterStop = [...order]
    await check()
    page.on('request', req => { if (new URL(req.url()).pathname === '/api/subagents/prompt') order.push('wake') })
    let released = false
    if (timing === 'settled') {
      drain.resolve()
      await expect.poll(() => adapter.notices.length, { timeout: limit }).toBe(1)
      await check()
      released = h.ctx.agents.get(child) === undefined
      await page.getByRole('button', { name: 'Send message', exact: true }).waitFor({ timeout: limit })
    }
    const woken = who(await submit(followup, true))
    let whileDraining: unknown = null
    if (timing === 'draining') {
      await check()
      whileDraining = { order: [...order], requests: [...adapter.requests], returned: [...returned] }
      drain.resolve()
    }
    await expect.poll(() => order.includes('newStart'), { timeout: limit }).toBe(true)
    // At this barrier the old invocation has drained and the new body has not returned.
    const barrier = { notices: symbolic(adapter.notices), tokens: tokens.size, sameAgent: objects[0] === objects[1] }
    await check()
    newBody.resolve()
    await page.getByText('Worker finished NEW_GOOD_VALUE', { exact: true }).waitFor({ timeout: limit })
    const shown = await readCards(page, offset)
    await page.reload()
    await page.getByText('Worker finished NEW_GOOD_VALUE', { exact: true }).waitFor({ timeout: limit })
    const reloaded = await readCards(page, offset)
    const oldValueShown = await page.getByText('OLD_LATE_VALUE', { exact: false }).count()
    await page.getByRole('navigation', { name: 'Session hierarchy' }).getByRole('button').first().click()
    const final = 'Parent sees ' + (timing === 'settled' ? 'aborted / ' : '') + 'completed NEW_GOOD_VALUE'
    await page.getByText(final, { exact: true }).waitFor({ timeout: limit })
    const owner = h.ctx.agents.get(parent)!
    await owner.whenIdle()
    await h.ctx.sessions.flush(owner.session)
    const parentDisk = await readLog(h, parent)
    const childDisk = await readLog(h, child)
    const header = { id: who(childDisk.header.id), parentSession: who(childDisk.header.parentSession as SessionId),
      origin: childDisk.header.origin }
    const descriptors = childDisk.own.filter(e => e.type === 'subagent/descriptor').map(e => e.data.provider)
    const calls = childDisk.own.filter(e => e.type === 'tool/call')
    const keys = calls.map(e => ({ name: e.data.name, generation: JSON.parse(e.data.arguments).generation,
      turn: e.data.turn - offset, callId: e.data.callId }))
    const audit = childDisk.own.filter(e => e.type === 'tool/result').map(e => ({ turn: e.data.turn - offset,
      callId: e.data.message.toolCallId, failed: !!e.data.message.isError, code: e.data.error?.code ?? null,
      values: markers(e.data.message.content) }))
    const ends = childDisk.own.filter(e => e.type === 'turn/end').map(e => ({ turn: e.data.turn - offset, reason: e.data.reason.kind }))
    const diskNotices = parentDisk.own.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
      ? [{ sender: who(e.data.source.senderSessionId), reason: e.data.source.stopReason, values: markers(e.data.content) }] : [])
    await check()
    return { frames, stopAccepted, afterStop, released, woken, whileDraining, barrier, bodies, order,
      requests: adapter.requests, returned, header, descriptors, keys, audit, ends, diskNotices,
      modelNotices: symbolic(adapter.notices), modelValues: adapter.modelValues, modelResults: adapter.modelResults,
      oldValueToModel: adapter.oldValueSeen,
      oldValueOnDisk: JSON.stringify([parentDisk.own, childDisk.own]).includes('OLD_LATE_VALUE'),
      oldValueShown, shown, reloaded }
  } finally {
    drain.resolve()
    newBody.resolve()
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(dir, { recursive: true, force: true }) }
    }
  }
}

const cases = (['spawn','fork'] as const).flatMap(provider => (['draining','settled'] as const).map(timing => ({ provider, timing, reuse: true })))
cases.push({ provider: 'spawn', timing: 'draining', reuse: false })
const inputs = (requestedInputs() as typeof cases | undefined) ?? cases
it.each(inputs)('$provider / $timing / reused=$reuse', input =>
  compareInputs(pathToFileURL(process.env.DSH_CHILD_REWAKE_LEAN!), '--observe', [input], observe), 75_000)
