import { execFileSync } from 'node:child_process'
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
import { defineTool, type ToolExecution } from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-tool-executor-ptc/types'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const provider = 'unit26-scripted'
const model = 'unit26-model'
const limit = 16_000
const done = 'UNIT26_VERIFICATION_COMPLETE'
const id = (label: string) => brandString<ToolCallId>(`unit26-${label}`)
type Mode = 'native' | 'ptc'
type Content = readonly { type: string; text?: string }[]
function text(content: Content): string {
  return content.flatMap(block => block.type === 'text' && block.text !== undefined ? [block.text] : []).join('\n')
}

type Call = { id: ToolCallId; name: string; args: object }
type Step = (options: GenerateOptions) => string | Call[] | Promise<string | Call[]>

class ScriptedAdapter extends LlmAdapter {
  private next = 0
  constructor(private readonly script: readonly Step[]) { super() }

  override async listModels(route: string) { return [{ provider: route, id: model, name: model }] }
  override async resolveModel(route: string, name: string) {
    return { provider: route, id: name, name, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const step = this.script[this.next++]
    if (!step) throw new Error('Unexpected additional model request')
    const answer = await step(options)
    if (typeof answer === 'string') {
      yield { type: 'block-start', index: 0, blockType: 'text' }
      yield { type: 'text-delta', index: 0, text: answer }
      yield { type: 'block-end', index: 0, block: { type: 'text', text: answer } }
    } else {
      for (const [index, call] of answer.entries()) {
        expect(options.tools?.some(schema => schema.name === call.name)).toBe(true)
        const args = JSON.stringify(call.args)
        yield { type: 'block-start', index, blockType: 'tool-call' }
        yield { type: 'tool-call-delta', index, id: call.id, name: call.name, argumentsDelta: args }
        yield { type: 'block-end', index, block: { type: 'tool-call', id: call.id, name: call.name, arguments: args } }
      }
    }
    yield { type: 'usage', usage: { inputTokens: 20, outputTokens: 10 } }
    yield { type: 'finish', reason: { kind: typeof answer === 'string' ? 'stop' : 'tool-calls' } }
  }
}

async function openFixture(mode: Mode, fixture: string, steps: readonly Step[]) {
  const overlay = join(fixture, 'overlay.yml')
  await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
  const host = await launchWebScaffold({
    agentPresets: { default: mode === 'ptc' ? 'ptc' : 'standard' }, extraOverlayPath: overlay,
  })
  host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], new ScriptedAdapter(steps)), 'unit26 scripted model')
  return host
}

async function openBrowser() {
  const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
  const executablePath = process.env.DSH_CALL_IDENTITY_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
  const browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
  return browser
}

async function connect(page: Page, host: WebScaffold) {
  await page.goto(host.authenticatedUrl)
  await connectFreshWorkspace(page, host.workspaceCwd)
  await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).waitFor({ timeout: limit })
}

async function submit(page: Page, prompt: string): Promise<SessionId> {
  const receipt = page.waitForResponse('**/api/session/prompt', { timeout: limit })
  const composer = page.locator('[data-composer-input]').first()
  await composer.fill(prompt)
  await composer.press('Enter')
  const reply = await receipt
  expect(await reply.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
  const request = reply.request().postDataJSON() as { payload: { args: { request: { sessionId: SessionId } } } }
  return request.payload.args.request.sessionId
}

function checkLean(scenario: Mode, output: unknown, verdict: 'accept' | 'reject' = 'accept') {
  const binary = process.env.DSH_CALL_IDENTITY_LEAN
  if (!binary) throw new Error('Run this suite through evidence/gate/unit26-call-identity/run.sh')
  const result = execFileSync(binary, {
    input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
  })
  expect(JSON.parse(result), JSON.stringify(output)).toMatchObject({ verdict })
}

type Identity = ReturnType<ReturnType<typeof identities>>
type Stage = 'policy' | 'guard' | 'wrapper' | 'body' | 'result'

// Allocate the same number only for the same object or opaque token. Reserve zero for absence.
function identities() {
  const refs = new Map<object | symbol, number>()
  function ref(value?: object | symbol) {
    if (value === undefined) return 0
    const known = refs.get(value)
    if (known !== undefined) return known
    const fresh = refs.size + 1
    refs.set(value, fresh)
    return fresh
  }
  return (exec: ToolExecution) => ({
    callId: exec.callId, rootCallId: exec.rootCallId, name: exec.name, session: exec.agent?.session.id,
    agent: ref(exec.agent), toolSet: ref(exec.toolSet), token: ref(exec.token),
    parent: exec.parent === undefined ? null : ref(exec.parent),
  })
}

const allowed = 'probe_allowed'
const denied = 'probe_denied'
const marker = 'UNIT26_BODY_OK'
const refusal = 'UNIT26_GUARD_DENIED'
const code = `inspect(await tools.probe_allowed({}));
try { await tools.probe_denied({}) } catch (error) { inspect(String(error)) }`

// smh may ask for one mode; the identity observation is compared by smh.
const inputs = (requestedInputs() as { mode: Mode }[] | undefined) ?? [{ mode: 'native' }, { mode: 'ptc' }]

/** Binds policy, body and durable call identity. */
async function observeIdentity({ mode }: { mode: Mode }) {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-call-identity-'))
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  const capture = identities()
  const visits: { stage: Stage; identity: Identity }[] = []
  const ids = mode === 'native' ? [id('a'), id('b')] : [id('root'), id('root:ptc:1'), id('root:ptc:2')]
  const names = mode === 'native' ? [allowed, denied] : ['run_code', allowed, denied]
  function observe(stage: Stage, exec: ToolExecution) {
    visits.push({ stage, identity: capture(exec) })
  }
  try {
    const scaffold = await openFixture(mode, fixture, [
      () => mode === 'native'
        ? [{ id: id('a'), name: allowed, args: {} }, { id: id('b'), name: denied, args: {} }]
        : [{ id: id('root'), name: 'run_code', args: { description: 'Observe sibling calls', code } }],
      options => {
        const results = options.messages.filter(message => message.role === 'tool')
        expect(results.map(r => [r.toolCallId, !!r.isError])).toEqual(mode === 'native'
          ? [[id('a'), false], [id('b'), true]] : [[id('root'), false]])
        expect(text(results[0]!.content)).toContain(marker)
        expect(text(results.at(-1)!.content)).toContain(refusal)
        return done
      },
    ])
    host = scaffold
    for (const name of [allowed, denied]) {
      scaffold.ctx.tools.register(defineTool({
        name, description: 'Return a fixed marker for the identity fixture.', parameters: {},
        output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: String(value) }] },
        async execute(_args, exec) { observe('body', exec); return marker },
      }))
    }
    scaffold.ctx.on('tools/pre-execute', async (exec, next) => { observe('policy', exec); return next() })
    scaffold.ctx.tools.guard(exec => {
      observe('guard', exec)
      return exec.name === denied ? refusal : undefined
    })
    scaffold.ctx.on('tools/execute', async (exec, next) => {
      observe('wrapper', exec)
      const original = exec.signal
      exec.signal = AbortSignal.any([original])
      try { return await next() } finally { exec.signal = original }
    })
    scaffold.ctx.on('tools/result', exec => { observe('result', exec) })
    browser = await openBrowser()
    const page = await newEnglishPage(browser)
    await connect(page, scaffold)
    const settled = scaffold.whenTurnSettled(45_000)
    void settled.catch(() => {})
    const session = await submit(page, 'Run the two attribution probes.')
    expect(await settled).toBe(session)
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    const events = await readPersistedEvents(scaffold, session)
    type StoredKey = { callId: ToolCallId; root: ToolCallId | null; parent: ToolCallId | null }
    const starts = events.flatMap<StoredKey & { name: string }>(event => {
      if (event.type === 'tool/call') return [{ callId: event.data.callId, name: event.data.name, parent: null, root: null }]
      if (event.type === 'tool/ptc-dispatch-start') return [{
        callId: event.data.subCallId, name: event.data.name, parent: event.data.parentCallId, root: event.data.rootCallId,
      }]
      return []
    })
    const ends = events.flatMap<StoredKey & { failed: boolean }>(event => {
      if (event.type === 'tool/result') return [{
        callId: event.data.message.toolCallId, root: null, parent: null, failed: !!event.data.message.isError,
      }]
      if (event.type === 'tool/ptc-dispatch') return [{
        callId: event.data.subCallId, parent: event.data.parentCallId, root: event.data.rootCallId, failed: event.data.isError,
      }]
      return []
    })
    expect(starts.map(e => [e.callId, e.name])).toEqual(ids.map((callId, n) => [callId, names[n]]))
    expect(ends.map(e => e.callId).sort()).toEqual([...ids].sort())
    expect([...new Set(visits.map(v => v.identity.callId))].sort()).toEqual([...ids].sort())
    const rows = ids.map(callId => {
      const begin = starts.find(s => s.callId === callId)!
      const end = ends.find(s => s.callId === callId)!
      const key = (e: StoredKey) => ({ session, callId: e.callId, root: e.root, parent: e.parent })
      return { visits: visits.filter(v => v.identity.callId === callId), started: key(begin), settled: key(end), failed: end.failed }
    })
    // Compare equality patterns; opaque runtime handles cannot be predicted numerically.
    const renumber = () => {
      const ids = new Map<number, number>()
      return (value: number) => {
        if (value === 0) return 0
        if (!ids.has(value)) ids.set(value, ids.size + 1)
        return ids.get(value)!
      }
    }
    const agent = renumber(), toolSet = renumber(), token = renumber()
    const sessionRole = (sid: string | undefined) => sid === session ? 'submitted' : 'other'
    const normalized = rows.map(row => ({
      failed: row.failed,
      started: {...row.started, session: sessionRole(row.started.session)},
      settled: {...row.settled, session: sessionRole(row.settled.session)},
      visits: row.visits.map(({stage, identity: i}) => ({stage, identity: {...i,
        session: sessionRole(i.session), agent: agent(i.agent), toolSet: toolSet(i.toolSet),
        token: token(i.token), parent: i.parent === null ? null : token(i.parent),
      }})),
    }))

    // Corrupt copies of the observation only after the Host and its log have been read.
    const misfiled = structuredClone(rows)
    misfiled[0]!.settled.callId = ids[1]!
    checkLean(mode, { session, rows: misfiled }, 'reject')
    const bodyRow = mode === 'native' ? 0 : 1
    for (const field of ['agent', 'toolSet', 'parent'] as const) {
      const altered = structuredClone(rows)
      const body = altered[bodyRow]!.visits.find(v => v.stage === 'body')!
      body.identity[field] = (body.identity[field] ?? 0) + 1000
      checkLean(mode, { session, rows: altered }, 'reject')
    }
    return { rows: normalized }
  } finally {
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(fixture, { recursive: true, force: true }) }
    }
  }
}

it.each(inputs)('$mode binds policy, body and durable call identity', input => {
  const binary = process.env.DSH_CALL_IDENTITY_LEAN
  if (!binary) throw new Error('Run this suite through evidence/gate/unit26-call-identity/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeIdentity)
}, 75_000)
