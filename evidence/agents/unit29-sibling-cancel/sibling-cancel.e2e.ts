import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-subagent'
import { defineTool } from '@deepseek-ai/dsh-tools'
import { launchWebScaffold, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage, showSessionPanel } from './support.ts'

const labels = ['ALPHA', 'BRAVO'] as const
type Label = typeof labels[number]
type Provider = 'spawn' | 'fork'
type Schedule = { targetLabel: Label; lateFirst: boolean }
type Content = readonly { type: string; text?: string }[]
const text = (content: Content) => content.map(b => b.text ?? '').join('\n')
const seedPrompt = 'Remember the parent history marker.'
const seedReply = 'Parent history acknowledged.'
const userPrompt = 'Delegate the two sibling checks.'
const task = (label: Label) => `Observe sibling probe ${label}.`
const shared = brandString<ToolCallId>('unit29-same')
const probe = 'sibling_probe'
const limit = 15_000
type Key = { session: SessionId; callId: ToolCallId }
type Audit = { key: Key; values: string[]; failed: boolean; code: string | null }
type Notice = { sender: SessionId; values: string[]; reason: string | undefined }
const markers = (content: Content) => text(content).match(/VALUE_(?:ALPHA|BRAVO)_(?:OK|LATE)/gu) ?? []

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

class FamilyAdapter extends LlmAdapter {
  parent?: SessionId
  readonly results = new Map<Label, Audit>()
  notices: Notice[] = []
  constructor(private firstEntered: Promise<void>, readonly providerKind: Provider) { super() }
  get delegationTool() { return this.providerKind === 'fork' ? 'subagent_fork' : 'subagent' }
  override async listModels(provider: string) { return [{ provider, id: 'fixture', name: 'fixture' }] }
  override async resolveModel(provider: string, id: string) { return { provider, id, name: id, contextWindow: 128_000 } }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const session = options.sessionId
    if (!session) throw new Error('Missing model session ID')
    const users = options.messages.filter(m => m.role === 'user')
    if (!this.parent && users.some(m => [seedPrompt, userPrompt].includes(text(m.content)))) this.parent = session
    const results = options.messages.filter(m => m.role === 'tool')
    if (session === this.parent) {
      if (!users.some(m => text(m.content) === userPrompt)) {
        yield* reply(seedReply)
        return
      }
      for (const [index, label] of labels.entries()) {
        const id = brandString<ToolCallId>('spawn-' + label)
        const ack = results.find(m => m.toolCallId === id)
        if (ack) {
          expect(ack.isError, text(ack.content)).toBeFalsy()
          continue
        }
        if (index === 1) await this.firstEntered
        expect(options.tools?.some(t => t.name === this.delegationTool)).toBe(true)
        yield* toolCall(id, this.delegationTool, { name: label.toLowerCase(), description: 'Probe ' + label, prompt: task(label) })
        return
      }
      this.notices = users.flatMap(m => m.source.kind === 'subagent-settled'
        ? [{ sender: m.source.senderSessionId, values: markers(m.content), reason: m.source.stopReason }] : [])
      yield* reply(this.notices.length
        ? 'Settlements: ' + this.notices.map(n => [n.reason, ...n.values].join(' ')).join(' / ')
        : 'Both delegations accepted.')
      return
    }
    const label = labels.find(l => users.some(m => text(m.content).includes(task(l))))
    expect(users.some(m => text(m.content) === seedPrompt)).toBe(this.providerKind === 'fork')
    if (!label) throw new Error('Child model request lacks its delegated task')
    if (!results.length) {
      expect(options.tools?.some(t => t.name === probe)).toBe(true)
      yield* toolCall(shared, probe, { label })
      return
    }
    expect(results).toHaveLength(1)
    expect(this.results.has(label)).toBe(false)
    const r = results[0]!
    const values = markers(r.content)
    this.results.set(label, { key: { session, callId: r.toolCallId }, values, failed: !!r.isError, code: null })
    yield* reply('Child finished ' + values.join(' '))
  }
}

async function readLog(host: WebScaffold, id: SessionId) {
  const handle = await host.ctx.sessionPersistence.open(id, 'read')
  try { return { header: handle.header, inherited: Number(handle.inheritedEventCount), events: (await handle.read()).events } } finally { await handle.close() }
}
function judge(input: Schedule, output: unknown, verdict: 'accept' | 'reject') {
  const response = execFileSync(process.env.DSH_SIBLING_CANCEL_LEAN!, {
    input: JSON.stringify({ id: 1, input, output }) + '\n', encoding: 'utf8',
  })
  expect(JSON.parse(response), JSON.stringify(output)).toMatchObject({ verdict })
}

const cases = (['spawn', 'fork'] as const).flatMap(provider => labels.flatMap(targetLabel =>
  [true, false].map(lateFirst => ({ provider, targetLabel, lateFirst }))))
it.each(cases)('$provider cancels $targetLabel with lateFirst=$lateFirst', async ({ provider, targetLabel, lateFirst }) => {
  const schedule = { targetLabel, lateFirst }
  const plan = JSON.parse(execFileSync(process.env.DSH_SIBLING_CANCEL_LEAN!, ['--predict'], {
    input: JSON.stringify({id: 1, input: schedule}) + '\n', encoding: 'utf8',
  })).output
  const lanePlan = JSON.parse(execFileSync(process.env.DSH_SIBLING_CANCEL_LEAN!, ['--lanes'], {
    input: JSON.stringify({id: 1, input: schedule}) + '\n', encoding: 'utf8',
  })).output
  const siblingLabel = targetLabel === 'ALPHA' ? 'BRAVO' : 'ALPHA'
  const dir = await mkdtemp(join(tmpdir(), 'dsh-siblings-'))
  const gates = { ALPHA: Promise.withResolvers<void>(), BRAVO: Promise.withResolvers<void>() }
  const aEntered = Promise.withResolvers<void>()
  const adapter = new FamilyAdapter(aEntered.promise, provider)
  const guarded = new Map<Label, Key>()
  const bodies = new Map<Label, { abortedAtReturn: boolean; valueReturned: string }>()
  const abortSignals: Key[] = []
  const tokens = new Set<symbol>()
  const entered: SessionId[] = []
  const finished: Key[] = []
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  function labelOf(raw: unknown): Label {
    if (raw === 'ALPHA' || raw === 'BRAVO') return raw
    throw new Error('Unexpected probe input')
  }
  try {
    const overlay = join(dir, 'model.yml')
    await writeFile(overlay, '- id: agent-default-model\n  config:\n    provider: unit29\n    model: fixture\n')
    const h = await launchWebScaffold({ extraOverlayPath: overlay, agentPresets: { default: 'standard' } })
    host = h
    h.ctx.effect(() => h.ctx.llm.registerAdapter(['unit29'], adapter), 'sibling fixture model')
    h.ctx.tools.guard(exec => {
      if (exec.name === probe) {
        const label = labelOf((exec.arguments as {label: string}).label)
        expect(guarded.has(label)).toBe(false)
        guarded.set(label, { session: exec.agent!.session.id, callId: exec.callId })
        tokens.add(exec.token)
      }
    })
    h.ctx.tools.register(defineTool({
      name: probe, description: 'Return a child-specific value after both probes are in flight.',
      parameters: { label: { type: 'string', required: true } },
      output: { schema: { type: 'string' }, render: (_args, v) => [{ type: 'text', text: String(v) }] },
      async execute(args, exec) {
        const label = labelOf(args.label)
        const child = exec.agent!.session.id
        const key = { session: child, callId: exec.callId }
        const signal = exec.signal
        expect(signal.aborted).toBe(false)
        const onAbort = () => { abortSignals.push(key) }
        signal.addEventListener('abort', onAbort, { once: true })
        entered.push(child)
        if (label === 'ALPHA') aEntered.resolve()
        // Deliberately drain an already-started body after cancellation.
        try { await gates[label].promise } finally { signal.removeEventListener('abort', onAbort) }
        const value = 'VALUE_' + label + (label === targetLabel ? '_LATE' : '_OK')
        expect(bodies.has(label)).toBe(false)
        bodies.set(label, { abortedAtReturn: signal.aborted, valueReturned: value })
        finished.push(key)
        return value
      },
    }))
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_SIBLING_CANCEL_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch({ executablePath })
    const page = await newEnglishPage(browser)
    await page.goto(h.authenticatedUrl)
    await connectFreshWorkspace(page, h.workspaceCwd)
    async function submit(prompt: string): Promise<SessionId> {
      const receipt = page.waitForResponse('**/api/session/prompt')
      const composer = page.locator('[data-composer-input]').first()
      await composer.fill(prompt)
      await composer.press('Enter')
      const r = await receipt
      expect(await r.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
      return r.request().postDataJSON().payload.args.request.sessionId
    }
    const parent = await submit(seedPrompt)
    await page.getByText(seedReply, { exact: true }).waitFor({ timeout: limit })
    await h.ctx.agents.get(parent)!.whenIdle()
    expect(await submit(userPrompt)).toBe(parent)
    await expect.poll(() => entered.length, { timeout: limit }).toBe(2)
    const labelOfSession = (id: SessionId) => labels.find(l => guarded.get(l)?.session === id)
    let stageIndex = 0
    async function check() {
      const lanes = []
      for (const label of labels) {
        const id = guarded.get(label)!.session
        const active = h.ctx.agents.get(id)
        if (active) await h.ctx.sessions.flush(active.session)
        const log = await readLog(h,id)
        const own = log.events.slice(log.inherited)
        lanes.push({starts:own.flatMap(e => e.type === 'tool/call' ? [e.data.callId] : []),
          results:own.flatMap(e => e.type === 'tool/result' ? [e.data.message.toolCallId] : []),
          values:own.flatMap(e => e.type === 'tool/result' ? markers(e.data.message.content) : [])})
      }
      await h.ctx.sessions.flush(h.ctx.agents.get(parent)!.session)
      const parentLog = await readLog(h,parent)
      const notices = parentLog.events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
        ? [{sender:labelOfSession(e.data.source.senderSessionId),reason:e.data.source.stopReason,values:markers(e.data.content)}] : [])
      expect({lanes, notices, signals:abortSignals.map(k => labelOfSession(k.session))}).toEqual(lanePlan[stageIndex++])
    }
    await check()
    expect(adapter.parent).toBe(parent)
    const target = guarded.get(targetLabel)!
    const sibling = guarded.get(siblingLabel)!
    expect(target.session).not.toBe(sibling.session)
    expect(target.callId).toBe(sibling.callId)
    await page.getByText('Both delegations accepted.', { exact: true }).waitFor({ timeout: limit })
    await h.ctx.agents.get(parent)!.whenIdle()
    const panel = await showSessionPanel(page)
    await panel.getByRole('treeitem', { name: new RegExp('Probe ' + targetLabel, 'i') }).press('Enter', { timeout: limit })
    const interrupt = page.waitForResponse('**/api/subagents/interruptByUser', { timeout: limit })
    await page.getByRole('button', { name: 'Stop generating' }).click({ timeout: limit })
    const receipt = await interrupt
    expect(await receipt.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
    expect(receipt.request().postDataJSON().payload.args).toMatchObject({ childSessionId: target.session })
    await page.getByRole('navigation', { name: 'Session hierarchy' }).getByRole('button').first().click()
    await check()
    expect(abortSignals).toEqual([target])
    expect(finished).toEqual([])
    expect(adapter.notices).toEqual([])
    const [first, second] = lateFirst ? [targetLabel, siblingLabel] : [siblingLabel, targetLabel]
    const firstKey = guarded.get(first)!
    gates[first].resolve()
    await expect.poll(() => adapter.notices.map(n => n.sender), { timeout: limit }).toEqual([firstKey.session])
    expect(finished).toEqual([firstKey])
    const symbolic = (notices: Notice[]) => notices.map(n => ({...n,
      sender: labels.find(label => guarded.get(label)?.session === n.sender)}))
    expect(symbolic(adapter.notices)).toEqual(plan.slice(0, 1))
    await check()
    gates[second].resolve()
    const ok = 'completed VALUE_' + siblingLabel + '_OK'
    const summary = lateFirst ? 'aborted / ' + ok : ok + ' / aborted'
    await page.getByText('Settlements: ' + summary, { exact: true }).waitFor({ timeout: limit })
    const owner = h.ctx.agents.get(parent)!
    await owner.whenIdle()
    await h.ctx.sessions.flush(owner.session)
    const disk = await readLog(h, parent)
    const calls = disk.events.filter(e => e.type === 'tool/call')
    expect(calls.map(e => [e.data.name, e.data.callId, JSON.parse(e.data.arguments)])).toEqual(
      labels.map(l => [adapter.delegationTool, 'spawn-' + l, { name: l.toLowerCase(), description: 'Probe ' + l, prompt: task(l) }]))
    const acks = disk.events.filter(e => e.type === 'tool/result')
    expect(acks.map(e => [e.data.message.toolCallId, !!e.data.message.isError]))
      .toEqual(labels.map(l => ['spawn-' + l, false]))
    const lateValue = 'VALUE_' + targetLabel + '_LATE'
    expect(JSON.stringify(disk.events)).not.toContain(lateValue)
    const diskNotices = disk.events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
      ? [{ sender: e.data.source.senderSessionId, reason: e.data.source.stopReason, values: markers(e.data.content) }] : [])
    async function child(label: Label) {
      const session = guarded.get(label)!.session
      const log = await readLog(h, session)
      expect(log.header).toMatchObject({ id: session, origin: 'subagent', delegationDepth: 1 })
      const inherited = log.events.slice(0, log.inherited)
      expect(inherited.some(e => e.type === 'assistant/message' && text(e.data.message.content) === seedReply)).toBe(provider === 'fork')
      const own = log.events.slice(log.inherited)
      const descriptors = own.filter(e => e.type === 'subagent/descriptor')
      expect(descriptors.map(e => [e.data.provider, e.data.label])).toEqual([[provider, 'Probe ' + label]])
      const starts = own.filter(e => e.type === 'tool/call')
      expect(starts.map(e => [e.data.name, JSON.parse(e.data.arguments).label])).toEqual([[probe, label]])
      const ends = own.filter(e => e.type === 'tool/result')
      expect(ends).toHaveLength(1)
      const m = ends[0]!.data.message
      const turnEnds = own.filter(e => e.type === 'turn/end')
      expect(turnEnds).toHaveLength(1)
      const reason = turnEnds[0]!.data.reason
      if (label === targetLabel) expect(reason).toMatchObject({ kind: 'aborted', reason: { kind: 'user' } })
      expect(JSON.stringify(own)).not.toContain(lateValue)
      const call = { session: log.header.id, callId: starts[0]!.data.callId }
      expect(call).toEqual(guarded.get(label))
      const model = adapter.results.get(label)
      return { parent: log.header.parentSession, call, ...bodies.get(label)!,
        audit: { key: { session: log.header.id, callId: m.toolCallId }, failed: !!m.isError,
          code: ends[0]!.data.error?.code ?? null, values: markers(m.content) },
        modelResults: model ? [model] : [], turnEnd: reason.kind }
    }
    expect(tokens.size).toBe(2)
    const out = { parent, target: await child(targetLabel), sibling: await child(siblingLabel), abortSignals,
      returns: finished, diskNotices, modelNotices: adapter.notices }
    await check()
    expect(stageIndex).toBe(lanePlan.length)
    expect(symbolic(diskNotices)).toEqual(plan)
    expect(symbolic(adapter.notices)).toEqual(plan)
    judge(schedule, out, 'accept')
    judge(schedule, { ...out, abortSignals: [target, sibling] }, 'reject')
    const leakedAudit = { ...out.sibling.audit, values: [lateValue] }
    judge(schedule, { ...out, sibling: { ...out.sibling, audit: leakedAudit, modelResults: [leakedAudit] } }, 'reject')
    const leakedNotices = diskNotices.map(n => n.sender === target.session ? { ...n, values: [lateValue] } : n)
    judge(schedule, { ...out, diskNotices: leakedNotices, modelNotices: leakedNotices }, 'reject')
  } finally {
    aEntered.resolve()
    for (const gate of Object.values(gates)) gate.resolve()
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(dir, { recursive: true, force: true }) }
    }
  }
}, 80_000)
