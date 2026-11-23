import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-subagent'
import { defineTool } from '@deepseek-ai/dsh-tools'
import { launchWebScaffold, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, expandTurnProcesses, newEnglishPage, showSessionPanel } from './support.ts'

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
    expect(JSON.stringify(messages)).not.toContain('OLD_LATE_VALUE')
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
      expect(r.toolCallId).toBe(this.reuse ? reused : distinct)
      expect(r.isError, text(r.content)).toBeFalsy()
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
function judge(schedule: { timing: Timing; reuse: boolean }, output: unknown, verdict: 'accept' | 'reject') {
  const res = execFileSync(process.env.DSH_CHILD_REWAKE_LEAN!, {
    input: JSON.stringify({ id: 1, input: schedule, output }) + '\n', encoding: 'utf8',
  })
  expect(JSON.parse(res), JSON.stringify(output)).toMatchObject({ verdict })
}

async function readCards(page: Page) {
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
    cards.push({ ...card, cancelled: /tool call aborted/i.test(body), values: body.match(/OLD_LATE_VALUE|NEW_GOOD_VALUE/gu) ?? [] })
  }
  return cards
}

const cases = (['spawn','fork'] as const).flatMap(provider => (['draining','settled'] as const).map(timing => ({ provider, timing, reuse: true })))
cases.push({ provider: 'spawn', timing: 'draining', reuse: false })
it.each(cases)('$provider / $timing / reused=$reuse', async ({ provider, timing, reuse }) => {
  const schedule = { timing, reuse }
  const plan = JSON.parse(execFileSync(process.env.DSH_CHILD_REWAKE_LEAN!, ['--predict'], {
    input: JSON.stringify({id: 1, input: schedule}) + '\n', encoding: 'utf8',
  })).output
  const wakeFrames = JSON.parse(execFileSync(process.env.DSH_CHILD_REWAKE_LEAN!, ['--wake-steps'], {
    input: JSON.stringify({id: 1, input: schedule}) + '\n', encoding: 'utf8',
  })).output
  const dir = await mkdtemp(join(tmpdir(), 'child-rewake-'))
  const drain = Promise.withResolvers<void>()
  const newBody = Promise.withResolvers<void>()
  const order: string[] = []
  const tokens = new Set<symbol>()
  const objects: object[] = []
  const returned: string[] = []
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
        expect(exec.callId).toBe(generation === 'new' && !reuse ? distinct : reused)
        expect(exec.agent!.id).toBe(adapter.child)
        expect(exec.signal.aborted).toBe(false)
        tokens.add(exec.token)
        objects.push(exec.agent!)
        if (generation === 'old') {
          exec.signal.addEventListener('abort', () => order.push('stop'), { once: true })
          await drain.promise
          expect(exec.signal.aborted).toBe(true)
          order.push('oldReturn')
          returned.push('OLD_LATE_VALUE')
          return 'OLD_LATE_VALUE'
        }
        expect(generation).toBe('new')
        order.push('newStart')
        await newBody.promise
        expect(exec.signal.aborted).toBe(false)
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
    let frame = 0
    async function check() {
      for (const id of [child,parent]) {
        const live = h.ctx.agents.get(id)
        if (live) await h.ctx.sessions.flush(live.session)
      }
      const childRows = (await readLog(h,child)).own
      // Fork inherits the seed turn; compare occurrence positions in this child's own journal.
      const opening = childRows.find(e => e.type === 'turn/start')
      if (!opening || opening.type !== 'turn/start') throw new Error('Missing first owned turn')
      const offset = opening.data.turn - 1
      const parentRows = (await readLog(h,parent)).own
      const notices = parentRows.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
        ? [{sender:e.data.source.senderSessionId === child ? 'child' : e.data.source.senderSessionId,
          reason:e.data.source.stopReason, values:markers(e.data.content)}] : [])
      expect({calls:childRows.flatMap(e => e.type === 'tool/call' ? [[e.data.turn-offset,e.data.callId]] : []),
        results:childRows.flatMap(e => e.type === 'tool/result' ? [[e.data.turn-offset,e.data.message.toolCallId]] : []),
        returned, notices}).toEqual(wakeFrames[frame++])
    }
    await check()
    await (await showSessionPanel(page)).getByRole('treeitem', { name: /Wake test worker/i }).press('Enter')
    const stop = page.waitForResponse('**/api/subagents/interruptByUser', { timeout: limit })
    await page.getByRole('button', { name: 'Stop generating' }).click()
    const stopped = await stop
    expect(stopped.request().postDataJSON().payload.args.childSessionId).toBe(child)
    expect((await stopped.json()).result.value.accepted).toBe(true)
    expect(order).toEqual(['stop'])
    await check()
    page.on('request', req => { if (new URL(req.url()).pathname === '/api/subagents/prompt') order.push('wake') })
    if (timing === 'settled') {
      drain.resolve()
      await expect.poll(() => adapter.notices.map(n => n.reason), { timeout: limit }).toEqual(['aborted'])
      await check()
      expect(h.ctx.agents.get(child)).toBeUndefined()
      await page.getByRole('button', { name: 'Send message', exact: true }).waitFor({ timeout: limit })
    }
    expect(await submit(followup, true)).toBe(child)
    if (timing === 'draining') {
      await check()
      expect(order).toEqual(['stop','wake'])
      expect(adapter.requests).toEqual(['old'])
      expect(returned).toEqual([])
      drain.resolve()
    }
    await expect.poll(() => order.includes('newStart'), { timeout: limit }).toBe(true)
    expect(order.indexOf('oldEnd')).toBeLessThan(order.indexOf('newStart'))
    expect(tokens.size).toBe(2)
    expect(objects[0] === objects[1]).toBe(timing === 'draining')
    // At this barrier the old invocation has drained and the new body has not returned.
    expect(adapter.notices.map(n => ({...n,sender:n.sender === child ? 'child' : n.sender})))
      .toEqual(plan.slice(0,-1))
    await check()
    newBody.resolve()
    await page.getByText('Worker finished NEW_GOOD_VALUE', { exact: true }).waitFor({ timeout: limit })
    const shown = await readCards(page)
    await page.reload()
    await page.getByText('Worker finished NEW_GOOD_VALUE', { exact: true }).waitFor({ timeout: limit })
    const reloaded = await readCards(page)
    expect(await page.getByText('OLD_LATE_VALUE', { exact: false }).count()).toBe(0)
    await page.getByRole('navigation', { name: 'Session hierarchy' }).getByRole('button').first().click()
    const final = 'Parent sees ' + (timing === 'settled' ? 'aborted / ' : '') + 'completed NEW_GOOD_VALUE'
    await page.getByText(final, { exact: true }).waitFor({ timeout: limit })
    const owner = h.ctx.agents.get(parent)!
    await owner.whenIdle()
    await h.ctx.sessions.flush(owner.session)
    const parentDisk = await readLog(h, parent)
    const childDisk = await readLog(h, child)
    expect(childDisk.header).toMatchObject({ id: child, parentSession: parent, origin: 'subagent' })
    expect(childDisk.own.filter(e => e.type === 'subagent/descriptor').map(e => e.data.provider)).toEqual([provider])
    expect(adapter.requests).toEqual(['old','new'])
    expect(returned).toEqual(['OLD_LATE_VALUE','NEW_GOOD_VALUE'])
    expect(JSON.stringify([parentDisk.own,childDisk.own])).not.toContain('OLD_LATE_VALUE')
    const calls = childDisk.own.filter(e => e.type === 'tool/call')
    expect(calls.map(e => [e.data.name, JSON.parse(e.data.arguments).generation])).toEqual([[probe,'old'],[probe,'new']])
    const keys = calls.map(e => ({ session: childDisk.header.id, turn: e.data.turn, callId: e.data.callId }))
    const results = childDisk.own.filter(e => e.type === 'tool/result')
    const audit = results.map(e => ({ key: { session: childDisk.header.id, turn: e.data.turn, callId: e.data.message.toolCallId },
      failed: !!e.data.message.isError, code: e.data.error?.code ?? null, values: markers(e.data.message.content) }))
    const boundaries = childDisk.own.filter(e => e.type === 'turn/end')
    expect(boundaries.map(e => e.data.turn)).toEqual(keys.map(k => k.turn))
    const diskNotices = parentDisk.own.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
      ? [{ sender: e.data.source.senderSessionId, reason: e.data.source.stopReason, values: markers(e.data.content) }] : [])
    const out = { oldCall: keys[0]!, newCall: keys[1]!, audit, ends: boundaries.map(e => e.data.reason.kind),
      modelValues: adapter.modelValues, order, diskNotices, modelNotices: adapter.notices, shown, reloaded }
    const symbolic = (notices: Notice[]) => notices.map(n => ({...n, sender: n.sender === child ? 'child' : n.sender}))
    await check()
    expect(frame).toBe(wakeFrames.length)
    expect(symbolic(diskNotices)).toEqual(plan)
    expect(symbolic(adapter.notices)).toEqual(plan)
    const correctCards = keys.map((k, i) => ({
      turn: k.turn, id: k.callId, state: i ? 'ok' : 'error', cancelled: !i, values: i ? ['NEW_GOOD_VALUE'] : [],
    }))
    const merged = [{ ...correctCards[1]!, turn: keys[0]!.turn }]
    const baselineMerge = reuse && process.env.DSH_UNIT30_EXPECT_CARD_MERGE === '1'
    const expectedCards = baselineMerge ? merged : correctCards
    expect(shown).toEqual(expectedCards)
    expect(reloaded).toEqual(expectedCards)
    judge(schedule, out, baselineMerge ? 'reject' : 'accept')

    // Use a known-valid control so each negative changes exactly one property.
    const control = { ...out, shown: correctCards, reloaded: correctCards }
    judge(schedule, control, 'accept')
    const bad = structuredClone(control)
    bad.audit[1]!.key.turn = bad.oldCall.turn
    judge(schedule, bad, 'reject')
    judge(schedule, { ...control, modelValues: ['OLD_LATE_VALUE'] }, 'reject')
    const leaked = diskNotices.map(n => n.reason === 'completed' ? { ...n, values: ['OLD_LATE_VALUE'] } : n)
    judge(schedule, { ...control, diskNotices: leaked, modelNotices: leaked }, 'reject')
    judge(schedule, { ...control, shown: merged }, 'reject')
    judge(schedule, { ...control, reloaded: merged }, 'reject')
    judge(schedule, { ...control, shown: [{ ...correctCards[0]!, cancelled: false }, correctCards[1]!] }, 'reject')
  } finally {
    drain.resolve()
    newBody.resolve()
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(dir, { recursive: true, force: true }) }
    }
  }
}, 75_000)
