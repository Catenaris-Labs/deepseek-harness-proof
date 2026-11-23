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
import { defineTool, type ToolExecution } from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-tool-executor-ptc/types'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage, requireBuilt } from './support.ts'

const limit = 16_000
const shared = brandString<ToolCallId>('unit27-shared')
const labels = ['ALPHA', 'BRAVO'] as const
type Label = typeof labels[number]
type Mode = 'native' | 'standardPtc' | 'composed' | 'deeper'

// Innermost to outermost, as consumed by the production program factory.
function bindings(mode: Mode): string[] {
  if (mode === 'deeper') return ['inner_program', 'middle_program', 'outer_program']
  return mode === 'composed' ? ['inner_program', 'outer_program'] : []
}
const prompt = (l: Label) => `Perform the identity check for ${l}.`
const final = (l: Label) => `Received RESULT_${l}`
type Content = readonly { type: string; text?: string }[]
const contentText = (c: Content) => c.map(b => b.text ?? '').join('\n')

function payload(content: Content) {
  const hits = contentText(content).match(/RESULT_(ALPHA|BRAVO)/gu)
  expect(hits).toHaveLength(1)
  return hits![0]!
}

function call(mode: Mode, label: Label) {
  if (mode === 'native') return { name: 'probe_leaf', args: { label } }
  let code = `inspect(await tools.probe_leaf(${JSON.stringify({ label })}))`
  for (const name of bindings(mode)) {
    const args = JSON.stringify({ description: 'Run next program level', code })
    code = `inspect((await tools.${name}(${args})).logs[0])`
  }
  // Direct self-recursion would require the reserved transport in this namespace.
  code = `if (typeof tools.run_code !== 'undefined') throw new Error('unexpected self binding');\n${code}`
  return { name: 'run_code', args: { description: 'Check the call tree', code } }
}

class ConcurrentAdapter extends LlmAdapter {
  readonly replies = new Map<Label, { callId: ToolCallId; payload: string }>()
  constructor(private mode: Mode) { super() }
  override async listModels(provider: string) { return [{ provider, id: 'fixture', name: 'fixture' }] }
  override async resolveModel(provider: string, id: string) { return { provider, id, name: id, contextWindow: 128_000 } }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const prompts = options.messages.filter(m => m.role === 'user').map(m => contentText(m.content))
    const owners = labels.filter(l => prompts.includes(prompt(l)))
    expect(owners).toHaveLength(1)
    const label = owners[0]!
    const results = options.messages.filter(m => m.role === 'tool')
    if (results.length === 0) {
      const c = call(this.mode, label)
      expect(options.tools?.some(t => t.name === c.name)).toBe(true)
      const args = JSON.stringify(c.args)
      yield { type: 'block-start', index: 0, blockType: 'tool-call' }
      yield { type: 'tool-call-delta', index: 0, id: shared, name: c.name, argumentsDelta: args }
      yield { type: 'block-end', index: 0, block: { type: 'tool-call', id: shared, name: c.name, arguments: args } }
    } else {
      expect(results).toHaveLength(1)
      const r = results[0]!
      expect(r.isError, contentText(r.content)).toBeFalsy()
      expect(this.replies.has(label)).toBe(false)
      const value = payload(r.content)
      this.replies.set(label, { callId: r.toolCallId, payload: value })
      const text = `Received ${value}`
      yield { type: 'block-start', index: 0, blockType: 'text' }
      yield { type: 'text-delta', index: 0, text }
      yield { type: 'block-end', index: 0, block: { type: 'text', text } }
    }
    yield { type: 'usage', usage: { inputTokens: 10, outputTokens: 10 } }
    yield { type: 'finish', reason: { kind: results.length ? 'stop' : 'tool-calls' } }
  }
}

async function submit(page: Page, label: Label): Promise<SessionId> {
  const receipt = page.waitForResponse('**/api/session/prompt')
  const composer = page.locator('[data-composer-input]').first()
  await composer.fill(prompt(label))
  await composer.press('Enter')
  const r = await receipt
  expect(await r.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
  return r.request().postDataJSON().payload.args.request.sessionId
}

type Link = { name: string; callId: string; parent: string | null; root: string }
async function journal(host: WebScaffold, session: SessionId, label: Label) {
  const agent = host.ctx.agents.get(session)!
  await host.ctx.sessions.flush(agent.session)
  const events = await readPersistedEvents(host, session)
  const starts: Link[] = []
  const finishes: Link[] = []
  const outputs: { session: SessionId; callId: string; payload: string }[] = []
  for (const event of events) {
    if (event.type === 'tool/call') {
      const { name, callId } = event.data
      // Native root rows only store the call ID. A root owns itself.
      starts.push({ name, callId, root: callId, parent: null })
    } else if (event.type === 'tool/ptc-dispatch-start' || event.type === 'tool/ptc-dispatch') {
      const { name, subCallId, parentCallId, rootCallId } = event.data
      const link = { name, callId: subCallId, parent: parentCallId, root: rootCallId }
      if (event.type === 'tool/ptc-dispatch-start') starts.push(link)
      else {
        expect(event.data.isError).toBe(false)
        expect(payload(event.data.content)).toBe(`RESULT_${label}`)
        finishes.push(link)
      }
    } else if (event.type === 'tool/result') {
      const m = event.data.message
      expect(m.isError).toBeFalsy()
      const root = starts.find(n => n.parent === null && n.callId === m.toolCallId)
      expect(root).toBeDefined()
      finishes.push(root!)
      outputs.push({ session, callId: m.toolCallId, payload: payload(m.content) })
    }
  }
  return { starts, finishes, disk: outputs[0]!, outputs }
}

function judge(mode: Mode, output: unknown, verdict = 'accept') {
  const reply = execFileSync(process.env.DSH_CONCURRENT_LINEAGE_LEAN!, {
    input: JSON.stringify({ id: 1, input: mode, output }) + '\n', encoding: 'utf8',
  })
  expect(JSON.parse(reply), JSON.stringify(output)).toMatchObject({ verdict })
}

it.each(['native', 'standardPtc', 'composed', 'deeper'] as const)('%s keeps overlapping agents and all reachable links distinct', async mode => {
  const plan = JSON.parse(execFileSync(process.env.DSH_CONCURRENT_LINEAGE_LEAN!, ['--predict'], {
    input: JSON.stringify({id: 1, input: mode}) + '\n', encoding: 'utf8',
  })).output
  const lanePlan = JSON.parse(execFileSync(process.env.DSH_CONCURRENT_LINEAGE_LEAN!, ['--lanes'], {
    input: JSON.stringify({id: 1, input: mode}) + '\n', encoding: 'utf8',
  })).output
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-lineage-'))
  const gates = { ALPHA: Promise.withResolvers<void>(), BRAVO: Promise.withResolvers<void>() }
  const bodies = new Map<Label, { session: SessionId; callId: ToolCallId; payload: string }>()
  const entered: SessionId[] = []
  const completed: SessionId[] = []
  const observed: ToolExecution[] = []
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  try {
    const overlay = join(fixture, 'model.yml')
    await writeFile(overlay, '- id: agent-default-model\n  config:\n    provider: unit27\n    model: fixture\n')
    const h = await launchWebScaffold({ extraOverlayPath: overlay, agentPresets: { default: mode === 'native' ? 'standard' : 'ptc' } })
    host = h
    const adapter = new ConcurrentAdapter(mode)
    h.ctx.effect(() => h.ctx.llm.registerAdapter(['unit27'], adapter), 'unit27 routed model')
    const leaf = defineTool({
      name: 'probe_leaf', description: 'Return this request’s marker after a controlled hold.',
      parameters: { label: { type: 'string', required: true } },
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: String(value) }] },
      async execute({ label }, exec) {
        if (label !== 'ALPHA' && label !== 'BRAVO') throw new Error('Unknown fixture label')
        const session = exec.agent!.session.id
        entered.push(session)
        await gates[label].promise
        const value = `RESULT_${label}`
        expect(bodies.has(label)).toBe(false)
        bodies.set(label, { session, callId: exec.callId, payload: value })
        completed.push(session)
        return value
      },
    })
    if (bindings(mode).length > 0) {
      // Use the Host loader so the program factory and the Node runtime share value classes.
      const { createRunCodeTool } = requireBuilt('@deepseek-ai/dsh-tool-executor-ptc/run-code') as
        typeof import('@deepseek-ai/dsh-tool-executor-ptc/run-code')
      const program = (name: string, child: ReturnType<typeof createRunCodeTool>) =>
        createRunCodeTool(h.ctx, { name, description: 'Run a private program binding.',
          runtime: h.ctx.ptcRuntime, tools: [child] })
      h.ctx.tools.register(bindings(mode).reduce<ReturnType<typeof createRunCodeTool>>(
        (child, name) => program(name, child), leaf))
    } else h.ctx.tools.register(leaf)
    h.ctx.tools.guard(exec => { observed.push({ ...exec }); return undefined })
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_CONCURRENT_LINEAGE_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch({ executablePath })
    const pages = { ALPHA: await newEnglishPage(browser), BRAVO: await newEnglishPage(browser) }
    for (const label of labels) {
      await pages[label].goto(h.authenticatedUrl)
      await connectFreshWorkspace(pages[label], h.workspaceCwd, label.toLowerCase())
    }
    const a = await submit(pages.ALPHA, 'ALPHA')
    await expect.poll(() => entered, { timeout: limit }).toEqual([a])
    const started = (session: SessionId) => observed.filter(e => e.agent?.session.id === session)
      .map(e => [e.callId, e.name, e.rootCallId])
    const expectedStarts = plan.map((e: {callId:string; name:string; root:string}) => [e.callId,e.name,e.root])
    expect(started(a)).toEqual(expectedStarts)
    let index = 0
    async function check(sessions: SessionId[]) {
      const lanes = []
      for (const [i, session] of sessions.entries()) {
        const {starts, finishes} = await journal(h, session, labels[i]!)
        lanes.push({starts, finishes})
      }
      expect(lanes).toEqual(lanePlan[index++])
    }
    await check([a])
    const b = await submit(pages.BRAVO, 'BRAVO')
    await expect.poll(() => entered, { timeout: limit }).toEqual([a,b])
    expect(started(b)).toEqual(expectedStarts)
    expect(a).not.toBe(b)
    expect(completed).toEqual([])
    await check([a,b])
    gates.BRAVO.resolve()
    async function expectReply(page: Page, label: Label, session: SessionId) {
      try { await page.getByText(final(label), { exact: true }).waitFor({ timeout: limit }) }
      catch (error) {
        const events = await readPersistedEvents(h, session)
        const messages = events.flatMap(e => {
          if (e.type === 'tool/ptc-dispatch') return [e.data.name + ': ' + contentText(e.data.content)]
          if (e.type === 'tool/result') return [contentText(e.data.message.content)]
          return []
        })
        throw new Error(`Missing final reply for ${label}; recorded tool results ${JSON.stringify(messages)}`, { cause: error })
      }
    }
    await expectReply(pages.BRAVO, 'BRAVO', b)
    expect(completed).toEqual([b])
    expect(adapter.replies.has('ALPHA')).toBe(false)
    expect(bodies.get('BRAVO')).toEqual({session:b, callId:plan.at(-1).callId, payload:'RESULT_BRAVO'})
    expect(bodies.has('ALPHA')).toBe(false)
    await check([a,b])
    gates.ALPHA.resolve()
    await expectReply(pages.ALPHA, 'ALPHA', a)

    await check([a,b])
    expect(index).toBe(lanePlan.length)
    const references = new Map<object, number>()
    function ref(obj?: object) {
      if (!obj) return 0
      if (!references.has(obj)) references.set(obj, references.size + 1)
      return references.get(obj)!
    }
    async function lane(session: SessionId, label: Label, foreign: Label) {
      expect(await pages[label].getByText(final(foreign), { exact: true }).count()).toBe(0)
      const disk = await journal(h, session, label)
      expect(disk.outputs).toHaveLength(1)
      expect(disk.starts).toEqual(plan)
      expect(disk.finishes).toEqual([...plan].reverse())
      const path = observed.filter(e => e.agent?.session.id === session)
      expect(path.map(e => e.name)).toEqual(disk.starts.map(n => n.name))
      for (const [i, e] of path.entries()) {
        expect(e.agent).toBe(h.ctx.agents.get(session))
        expect(e.toolSet).toBe(path[0]!.toolSet)
        expect([e.callId, e.rootCallId]).toEqual([disk.starts[i]!.callId, disk.starts[i]!.root])
        expect(e.parent).toBe(i ? path[i - 1]!.token : undefined)
      }
      return { session, agent: ref(path[0]!.agent), toolSet: ref(path[0]!.toolSet), ...disk,
        body: bodies.get(label)!, model: { session, ...adapter.replies.get(label)! } }
    }
    const output = { a: await lane(a, 'ALPHA', 'BRAVO'), b: await lane(b, 'BRAVO', 'ALPHA'), entered, completed }
    expect(new Set(observed.map(e => e.token)).size).toBe(observed.length)
    judge(mode, output)
    judge(mode, { ...output, a: { ...output.a, disk: output.b.disk } }, 'reject')
    if (bindings(mode).length > 0) {
      for (const field of ['parent', 'root'] as const) {
        const altered = structuredClone(output)
        const deepest = altered.a.finishes[0]!
        deepest[field] = field === 'parent' ? deepest.root : deepest.parent!
        judge(mode, altered, 'reject')
      }
    }
  } finally {
    for (const gate of Object.values(gates)) gate.resolve()
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(fixture, { recursive: true, force: true }) }
    }
  }
}, 90_000)
