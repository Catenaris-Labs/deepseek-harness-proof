import { existsSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-subagent'
import { defineTool } from '@deepseek-ai/dsh-tools'
import { launchWebScaffold, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const labels = ['ALPHA', 'BRAVO'] as const
type Label = typeof labels[number]
type Provider = 'spawn' | 'fork'
type Scenario = 'bothSuccess' | 'mixed'
type Content = readonly { type: string; text?: string }[]
const text = (content: Content) => content.map(b => b.text ?? '').join('\n')
const seedPrompt = 'Remember the parent history marker.'
const seedReply = 'Parent history acknowledged.'
const userPrompt = 'Delegate the two sibling checks.'
const task = (label: Label) => `Observe sibling probe ${label}.`
const shared = brandString<ToolCallId>('unit28-same')
const probe = 'sibling_probe'
const limit = 15_000
type Key = { child: SessionId; callId: ToolCallId }
type Result = { key: Key; value: string; failed: boolean }
type Notice = { sender: SessionId; value: string }
function marker(content: Content) {
  const hits = text(content).match(/VALUE_(?:ALPHA|BRAVO)_(?:OK|ERROR)/gu)
  if (hits?.length !== 1) throw new Error('Expected one child result marker in ' + text(content).slice(0, 300))
  return hits[0]!
}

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
  readonly results = new Map<Label, Result>()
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
        ? [{ sender: m.source.senderSessionId, value: marker(m.content) }] : [])
      yield* reply(this.notices.length === 2
        ? 'Collected ' + this.notices.map(n => n.value).join(' then ') : 'Waiting for sibling results.')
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
    const value = marker(r.content)
    this.results.set(label, { key: { child: session, callId: r.toolCallId }, value, failed: !!r.isError })
    yield* reply('Child finished ' + value)
  }
}

async function readLog(host: WebScaffold, id: SessionId) {
  const handle = await host.ctx.sessionPersistence.open(id, 'read')
  try { return { header: handle.header, inherited: Number(handle.inheritedEventCount), events: (await handle.read()).events } } finally { await handle.close() }
}
const cases = [
  { provider: 'spawn', scenario: 'bothSuccess' }, { provider: 'spawn', scenario: 'mixed' },
  { provider: 'fork', scenario: 'bothSuccess' }, { provider: 'fork', scenario: 'mixed' },
] as { provider: Provider; scenario: Scenario }[]
// smh may ask for a subset of the cases; the observation is compared by smh.
const inputs = (requestedInputs() as typeof cases | undefined) ?? cases

async function observeSiblings({ provider, scenario }: { provider: Provider; scenario: Scenario }) {
  const stages: object[] = []
  const dir = await mkdtemp(join(tmpdir(), 'dsh-siblings-'))
  const gates = { ALPHA: Promise.withResolvers<void>(), BRAVO: Promise.withResolvers<void>() }
  const aEntered = Promise.withResolvers<void>()
  const adapter = new FamilyAdapter(aEntered.promise, provider)
  const guarded = new Map<Label, Key>()
  const bodies = new Map<Label, Result>()
  const tokens = new Set<symbol>()
  const entered: SessionId[] = []
  const finished: SessionId[] = []
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  function labelOf(raw: unknown): Label {
    if (raw === 'ALPHA' || raw === 'BRAVO') return raw
    throw new Error('Unexpected probe input')
  }
  try {
    const overlay = join(dir, 'model.yml')
    await writeFile(overlay, '- id: agent-default-model\n  config:\n    provider: unit28\n    model: fixture\n')
    const h = await launchWebScaffold({ extraOverlayPath: overlay, agentPresets: { default: 'standard' } })
    host = h
    h.ctx.effect(() => h.ctx.llm.registerAdapter(['unit28'], adapter), 'sibling fixture model')
    h.ctx.tools.guard(exec => {
      if (exec.name === probe) {
        const label = labelOf((exec.arguments as {label: string}).label)
        expect(guarded.has(label)).toBe(false)
        guarded.set(label, { child: exec.agent!.session.id, callId: exec.callId })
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
        entered.push(child)
        if (label === 'ALPHA') aEntered.resolve()
        await gates[label].promise
        const failed = scenario === 'mixed' && label === 'BRAVO'
        const value = 'VALUE_' + label + (failed ? '_ERROR' : '_OK')
        expect(bodies.has(label)).toBe(false)
        bodies.set(label, { key: { child, callId: exec.callId }, value, failed })
        finished.push(child)
        if (failed) throw new Error(value)
        return value
      },
    }))
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_SIBLING_AGENTS_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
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
    const labelOfSession = (id: SessionId) => labels.find(l => guarded.get(l)?.child === id)
    async function check() {
      const lanes = []
      for (const label of labels) {
        const id = guarded.get(label)!.child
        const active = h.ctx.agents.get(id)
        if (active) await h.ctx.sessions.flush(active.session)
        const log = await readLog(h,id)
        const own = log.events.slice(log.inherited)
        lanes.push({starts:own.flatMap(e => e.type === 'tool/call' ? [e.data.callId] : []),
          results:own.flatMap(e => e.type === 'tool/result' ? [e.data.message.toolCallId] : []),
          values:own.flatMap(e => e.type === 'tool/result' ? [marker(e.data.message.content)] : [])})
      }
      await h.ctx.sessions.flush(h.ctx.agents.get(parent)!.session)
      const parentLog = await readLog(h,parent)
      const notices = parentLog.events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
        ? [{sender:labelOfSession(e.data.source.senderSessionId), value:marker(e.data.content)}] : [])
      stages.push({ lanes, notices, signals: [] })
    }
    await check()
    expect(adapter.parent).toBe(parent)
    const [first, second] = scenario === 'mixed' ? labels : ['BRAVO', 'ALPHA'] as const
    expect(finished).toEqual([])
    gates[first].resolve()
    await expect.poll(() => adapter.notices.length, { timeout: limit }).toBe(1)
    expect(adapter.notices[0]!.sender).toBe(guarded.get(first)!.child)
    expect(adapter.results.has(second)).toBe(false)
    const symbolic = (notices: Notice[]) => notices.map(n => ({...n,
      sender: labels.find(label => guarded.get(label)?.child === n.sender)}))
    await check()
    gates[second].resolve()
    const values = scenario === 'mixed' ? 'VALUE_ALPHA_OK then VALUE_BRAVO_ERROR' : 'VALUE_BRAVO_OK then VALUE_ALPHA_OK'
    await page.getByText('Collected ' + values, { exact: true }).waitFor({ timeout: limit })
    const owner = h.ctx.agents.get(parent)!
    await owner.whenIdle()
    await h.ctx.sessions.flush(owner.session)
    const disk = await readLog(h, parent)
    const calls = disk.events.filter(e => e.type === 'tool/call')
    expect(calls.map(e => [e.data.name, e.data.callId, JSON.parse(e.data.arguments).name])).toEqual(
      labels.map(l => [adapter.delegationTool, 'spawn-' + l, l.toLowerCase()]))
    const acks = disk.events.filter(e => e.type === 'tool/result')
    expect(acks.map(e => [e.data.message.toolCallId, !!e.data.message.isError])).toEqual(labels.map(l => ['spawn-' + l, false]))
    const diskNotices = disk.events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
      ? [{ sender: e.data.source.senderSessionId, value: marker(e.data.content) }] : [])
    async function child(label: Label) {
      const session = guarded.get(label)!.child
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
      return { session: log.header.id, parent: log.header.parentSession, guard: guarded.get(label)!, body: bodies.get(label)!,
        auditCall: { child: log.header.id, callId: starts[0]!.data.callId },
        auditResult: { key: { child: log.header.id, callId: m.toolCallId }, value: marker(m.content), failed: !!m.isError },
        modelResult: adapter.results.get(label)! }
    }
    const out = { parent, a: await child('ALPHA'), b: await child('BRAVO'), entered, finished,
      diskNotices, parentModelNotices: adapter.notices }
    await check()
    const facts = (c: Awaited<ReturnType<typeof child>>) => ({
      ownSession: [c.guard.child, c.body.key.child, c.auditCall.child, c.auditResult.key.child, c.modelResult.key.child]
        .every(id => id === c.session),
      parentLinked: c.parent === parent,
      callIds: [c.guard.callId, c.body.key.callId, c.auditCall.callId, c.auditResult.key.callId, c.modelResult.key.callId],
      values: [c.body.value, c.auditResult.value, c.modelResult.value],
      failed: [c.body.failed, c.auditResult.failed, c.modelResult.failed],
    })
    return {
      stages, notices: symbolic(diskNotices), modelNotices: symbolic(adapter.notices),
      children: [facts(out.a), facts(out.b)], distinctChildren: out.a.session !== out.b.session, tokens: tokens.size,
    }
  } finally {
    aEntered.resolve()
    for (const gate of Object.values(gates)) gate.resolve()
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(dir, { recursive: true, force: true }) }
    }
  }
}

it.each(inputs)('$provider / $scenario isolates sibling calls', input => {
  const binary = process.env.DSH_SIBLING_AGENTS_LEAN
  if (!binary) throw new Error('Run this suite through evidence/agents/unit28-sibling-agents/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeSiblings)
}, 80_000)
