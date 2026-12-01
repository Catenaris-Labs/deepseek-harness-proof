import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { FiberState, Logger } from '@deepseek-ai/cordis'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type {} from '@deepseek-ai/dsh-permission-presets'
import type {} from '@deepseek-ai/dsh-agent-preset-registry'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-session-projection'
import { AUTO_REVIEW_FIXTURE } from '../auto-review-fixture.ts'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const provider = 'unit12-scripted'
const model = 'same-route'
const done = 'UNIT12_TURN_COMPLETED'
const limit = 18_000
const inactiveProjection = 'cannot get required service "sessionProjections" in inactive context'
const absent = ['bash', 'glob', 'grep']
const names = ['bash', 'write', 'write', 'read'] as const
const markerFile = (index: number) => `removal-marker-${index}.txt`
const calls = names.map((name, index) => {
  const file = markerFile(index)
  const contents = `unit12-marker-${index}`
  let args: object
  switch (name) {
    case 'bash':
      args = { command: `printf %s ${contents} > ${file}`, description: 'Write the initial marker' }
      break
    case 'write':
      args = { file_path: file, content: contents }
      break
    case 'read':
      args = { file_path: markerFile(1) }
      break
  }
  return { id: brandString<ToolCallId>(`unit12-call-${index}`), name, file, contents, args: JSON.stringify(args) }
})

function inPreset(context: object, presetKey: object): boolean {
  for (let owner: object | null = context; owner !== null; owner = Object.getPrototypeOf(owner)) {
    for (const symbol of Object.getOwnPropertySymbols(owner)) {
      if (Object.getOwnPropertyDescriptor(owner, symbol)?.value === presetKey) return true
    }
  }
  return false
}

function* completion(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
  yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

class ScriptedAdapter extends LlmAdapter {
  readonly requested: GenerateOptions[] = []
  readonly reviewed: { index: number; signal: AbortSignal | undefined; sessionId: SessionId | undefined }[] = []
  readonly firstReview = Promise.withResolvers<void>()
  readonly afterFirst = Promise.withResolvers<void>()
  readonly dependencyReview = Promise.withResolvers<void>()

  constructor(private readonly stopProjections: boolean) {
    super()
  }

  override async listModels(requestProvider: string) {
    return [{ provider: requestProvider, id: model, name: model }]
  }

  override async resolveModel(requestProvider: string, id: string) {
    return { provider: requestProvider, id, name: id, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    if (options.purpose === 'auto-review') {
      expect(options.system).toMatch(/^REVIEW_POLICY\n/)
      const block = options.messages.at(-1)?.content[0]
      if (block?.type !== 'text') throw new Error('Auto review did not see its pending action')
      const pending = JSON.parse(block.text) as { kind?: string; name?: string; arguments?: string }
      expect(pending.kind).toBe('tool-call')
      const index = calls.findIndex(call => call.args === pending.arguments && call.name === pending.name)
      expect(index).toBeGreaterThanOrEqual(0)
      this.reviewed.push({ index, signal: options.signal, sessionId: options.sessionId })
      if (index === 0) await this.firstReview.promise
      if (index === 2 && this.stopProjections) await this.dependencyReview.promise
      yield* completion(JSON.stringify({ risk: 'low', decision: 'allow' }))
      return
    }

    const index = this.requested.length
    this.requested.push(options)
    const call = calls[index]
    if (!call) {
      yield* completion(done)
      return
    }
    if (index === 1) await this.afterFirst.promise
    expect(options.tools?.some(schema => schema.name === call.name)).toBe(true)
    yield { type: 'block-start', index: 0, blockType: 'tool-call' }
    yield { type: 'tool-call-delta', index: 0, id: call.id, name: call.name, argumentsDelta: call.args }
    yield { type: 'block-end', index: 0, block: { type: 'tool-call', id: call.id, name: call.name, arguments: call.args } }
    yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }

  releaseAll(): void {
    this.firstReview.resolve()
    this.afterFirst.resolve()
    this.dependencyReview.resolve()
  }
}

const scenarios = [
  { name: 'unload two tool plugins between calls', removeDuringReview: false, stopProjections: false },
  { name: 'unload the Bash plugin while its review is pending', removeDuringReview: true, stopProjections: false },
  { name: 'withdraw the projection provider after the tool removals', removeDuringReview: false, stopProjections: true },
]

type Scenario = { removeDuringReview: boolean; stopProjections: boolean }
// smh may ask for a subset of the scenarios; the observation is compared by smh.
const inputs = (requestedInputs() as Scenario[] | undefined)
  ?? scenarios.map(({ removeDuringReview, stopProjections }) => ({ removeDuringReview, stopProjections }))

async function observeRemoval({ removeDuringReview, stopProjections }: Scenario) {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-tool-removal-proof-'))
  const adapter = new ScriptedAdapter(stopProjections)
  const audit: SessionEvent[] = []
  const diagnostics: string[] = []
  const faults: Record<string, unknown> = {}
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  let draining: Promise<unknown> | undefined
  let restoreProjection: (() => Promise<void>) | undefined

  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const host = await launchWebScaffold({
      ...AUTO_REVIEW_FIXTURE, extraOverlayPath: [AUTO_REVIEW_FIXTURE.extraOverlayPath, overlay],
    })
    scaffold = host
    host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], adapter), 'unit12 scripted LLM adapter')
    host.ctx.on('session/event', (_session, event) => { audit.push(event) })
    host.ctx.logger.exporter({
      export(message) {
        if (message.type === 'error' || message.type === 'warn') diagnostics.push(Logger.format(this, message))
      },
    })
    const projectionEntry = [...host.ctx.loader.entries()].find(entry => entry.options.id === 'session-projection')
    const permissionsEntry = [...host.ctx.loader.entries()].find(entry => entry.options.id === 'permission')
    if (!projectionEntry?.fiber || !permissionsEntry?.fiber) throw new Error('Web profile projection owners missing')
    const projectionFiber = projectionEntry.fiber.ctx.fiber
    const oldPermissions = host.ctx.permissionPresets
    const oldConsumer = permissionsEntry.fiber.ctx
    expect(oldConsumer.sessionProjections.snapshot).toBeTypeOf('function')
    const autoFiber = [...host.ctx.loader.entries()].find(entry => entry.options.id === 'auto-review')?.fiber
    expect(autoFiber?.state).toBe(FiberState.ACTIVE)

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_TOOL_REMOVAL_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await page.goto(host.authenticatedUrl, { waitUntil: 'load' })
    await connectFreshWorkspace(page, host.workspaceCwd)
    const workspace = join(host.workspaceCwd, 'workspace')

    async function markerExists(index: number): Promise<boolean> {
      const call = calls[index]!
      const contents = await readFile(join(workspace, call.file), 'utf8').catch((error: NodeJS.ErrnoException) => {
        if (error.code !== 'ENOENT') throw error
        return undefined
      })
      if (contents === undefined) return false
      expect(contents).toBe(call.contents)
      return true
    }

    const composer = page.locator('[data-composer-input]').first()
    await composer.fill('/permission auto')
    await composer.press('Enter')
    await page.getByRole('button', { name: 'Access mode, current: Auto review' }).waitFor({ timeout: limit })
    const settled = stopProjections ? undefined : host.whenTurnSettled(55_000)
    void settled?.catch(() => {})
    await composer.fill('Write and read the prescribed temporary markers.')
    await composer.press('Enter')

    await expect.poll(() => adapter.reviewed.map(review => review.index), { timeout: limit }).toEqual([0])
    expect(adapter.requested[0]?.tools?.map(schema => schema.name)).toEqual(expect.arrayContaining(absent))
    const firstReview = adapter.reviewed[0]!
    const sessionId = firstReview.sessionId
    if (!sessionId) throw new Error('The review request has no session')
    const agent = host.ctx.agents.get(sessionId)
    if (!agent) throw new Error('The browser session has no live Agent')
    expect(host.ctx.permissionPresets.current(agent.session)).toBe('auto')
    const events = () => agent.session.snapshotEvents()
    const resultFor = (index: number) => events().find(event =>
      event.type === 'tool/result' && event.data.message.toolCallId === calls[index]!.id)
    const removals = () => events().flatMap(event => event.type === 'developer/message'
      ? event.data.message.content.flatMap(block => block.type === 'tool-removal' ? [block.toolName] : []) : [])
    const stages: object[] = []
    async function checkpoint() {
      let oldReader = true
      try { void oldConsumer.sessionProjections } catch { oldReader = false }
      stages.push({oldReader,preset:oldPermissions.current(agent.session),
        files:await Promise.all([0,1,2].map(markerExists))})
    }
    await checkpoint()
    if (!removeDuringReview) {
      adapter.firstReview.resolve()
      await expect.poll(() => resultFor(0)?.seq, { timeout: limit }).toBeTypeOf('number')
      expect(await markerExists(0)).toBe(true)
    }

    // Match the live preset by its opaque key. The test runner and the built
    // host can load different copies of the scope module's private symbol.
    expect(host.ctx.agentPresets.composedPreset(agent.ctx)).toBe('standard')
    const preset = await host.ctx.agentPresets.acquireScope('standard')
    try {
      const active = [...host.ctx.registry.values()].flatMap(runtime => [...runtime.fibers])
        .filter(fiber => fiber.state === FiberState.ACTIVE && inPreset(fiber.ctx, preset.key))
      for (const name of ['tool-bash', 'tool-fs-search']) {
        const entries = [...new Set(active.flatMap(fiber => fiber.entry?.options.id === name ? [fiber.entry] : []))]
        expect(entries.map(entry => entry.options.id)).toEqual([name])
        await entries[0]!.update({ disabled: true })
        expect(entries[0]!.disabled).toBe(true)
        expect(entries[0]!.fiber?.state).not.toBe(FiberState.ACTIVE)
      }
    } finally {
      await preset[Symbol.asyncDispose]()
    }
    expect(projectionEntry.fiber?.ctx.fiber).toBe(projectionFiber)
    expect(projectionFiber.state).toBe(FiberState.ACTIVE)
    expect(host.ctx.sessionProjections.snapshot).toBeTypeOf('function')
    expect(host.ctx.permissionPresets.current(agent.session)).toBe('auto')
    await checkpoint()
    if (removeDuringReview) expect(firstReview.signal?.aborted).toBe(false)
    adapter.firstReview.resolve()
    adapter.afterFirst.resolve()

    await expect.poll(() => removals().sort(), { timeout: limit }).toEqual(absent)
    let oldGetterInactive = false
    let reviewAbort: string | null = null
    let retainedPreset: string | null = null
    let oldAutoAvailable: boolean | null = null
    if (stopProjections) {
      await expect.poll(() => adapter.reviewed.map(review => review.index), { timeout: limit }).toEqual([0, 1, 2])
      const activeReview = adapter.reviewed[2]!
      expect(activeReview.signal?.aborted).toBe(false)
      expect(await markerExists(2)).toBe(false)
      restoreProjection = async () => {
        await projectionEntry.update({ disabled: false })
        await host.ctx.loader.await()
      }
      await checkpoint()
      draining = projectionEntry.update({ disabled: true })
      void draining.catch(() => {})
      await expect.poll(() => host.ctx.get('sessionProjections'), { timeout: limit }).toBeUndefined()
      await expect.poll(() => activeReview.signal?.aborted, { timeout: limit }).toBe(true)
      const reason: unknown = activeReview.signal?.reason
      reviewAbort = reason instanceof Error ? reason.message : String(reason)
      faults.reviewAbort = reviewAbort
      adapter.dependencyReview.resolve()
      await draining
      try {
        void oldConsumer.sessionProjections
      } catch (error) {
        faults.oldGetter = String(error)
        oldGetterInactive = String(error).includes(inactiveProjection)
      }
      retainedPreset = oldPermissions.current(agent.session)
      oldAutoAvailable = oldPermissions.names.includes('auto')
      expect(host.ctx.sessions.list().some(session => session.id === sessionId)).toBe(false)
      await checkpoint()
      await restoreProjection()
      restoreProjection = undefined
      expect(host.ctx.sessionProjections.snapshot).toBeTypeOf('function')
      expect(host.ctx.permissionPresets.names).toContain('auto')
      const persisted = await readPersistedEvents(host, sessionId)
      const storedEnd = persisted.find(event => event.type === 'turn/end')
      expect(storedEnd?.data).toEqual(events().find(event => event.type === 'turn/end')?.data)
      const storedWrite = persisted.find(event => event.type === 'tool/result'
        && event.data.message.toolCallId === calls[2]!.id)
      expect(storedWrite?.data).toEqual(resultFor(2)?.data)
    }

    if (!stopProjections) {
      expect(await settled).toBe(sessionId)
      await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
      await page.getByRole('button', { name: 'Access mode, current: Auto review' }).waitFor({ timeout: limit })
      expect(host.ctx.agents.get(sessionId)?.ctx.fiber).toBe(agent.ctx.fiber)
      expect(consoleWatch.pageErrors).toEqual([])
    }
    await checkpoint()
    if (!stopProjections) await host.ctx.sessions.flush(agent.session)
    const journal = await readPersistedEvents(host,sessionId)
    const auditRows = (log:readonly SessionEvent[]) => log.filter(e =>
      ['tool/result','permission/preset','turn/end'].includes(e.type))
    expect(auditRows(journal)).toEqual(auditRows(events()))
    const turns = events().filter(event => event.type === 'turn/start')
    const endings = events().filter(event => event.type === 'turn/end')
    const toolCalls = events().filter(event => event.type === 'tool/call')
    const results = events().filter(event => event.type === 'tool/result')
    expect(turns).toHaveLength(1)
    expect(endings).toHaveLength(1)
    expect(results.every(result => result.data.turn === turns[0]!.data.turn)).toBe(true)
    const removed = events().find(event => event.type === 'developer/message'
      && event.data.message.content.some(block => block.type === 'tool-removal'))
    expect(removed?.seq).toBeLessThan(toolCalls[2]!.seq)
    expect(results.map(result => result.data.message.toolCallId)).toEqual(toolCalls.map(call => call.data.callId))
    const output = {
      removals: removals().sort(),
      oldGetterInactive,
      hostInactiveProjection: diagnostics.some(message => message.includes(inactiveProjection)),
      reviewAbort,
      retainedPreset,
      oldAutoAvailable,
      presets: events().filter(event => event.type === 'permission/preset').map(event => event.data.preset),
      reviews: adapter.reviewed.map(item => item.index),
      callCount: toolCalls.length,
      turnEnd: endings[0]!.data.reason.kind,
      cancelCause: endings[0]!.data.reason.kind === 'aborted' ? endings[0]!.data.reason.reason.kind : null,
      results: await Promise.all(results.map(async (result, index) => ({
        id: result.data.message.toolCallId,
        executed: calls[index]!.name === 'read'
          ? result.data.message.content.some(block => block.type === 'text' && block.text.includes(calls[1]!.contents))
          : await markerExists(index),
        isError: result.data.message.isError === true,
        errorCode: result.data.error?.code ?? null,
        inactiveProjection: result.data.message.content.some(block =>
          block.type === 'text' && block.text.includes(inactiveProjection))
          || result.data.error?.reason?.includes(inactiveProjection) === true,
      }))),
    }
    return { stages, ...output }
  } catch (error) {
    const transcript = audit.flatMap<{ seq: number; type: string; data: unknown }>(event => {
      switch (event.type) {
        case 'turn/start':
        case 'turn/end':
        case 'permission/preset':
        case 'tool/call':
        case 'tool/result':
          return [{ seq: event.seq, type: event.type, data: event.data }]
        case 'developer/message':
          return event.data.message.source.kind === 'tool-registry'
            ? [{ seq: event.seq, type: event.type, data: event.data.message.content }] : []
        default: return []
      }
    })
    throw new Error(
      `${String(error)}\nAudit: ${JSON.stringify(transcript)}\nObservations: ${JSON.stringify(faults)}\n`
      + `Host diagnostics: ${JSON.stringify(diagnostics)}`,
      { cause: error },
    )
  } finally {
    adapter.releaseAll()
    await draining?.catch(() => {})
    try {
      await restoreProjection?.()
    } finally {
      try {
        await browser?.close()
      } finally {
        try {
          await scaffold?.close()
        } finally {
          await rm(fixture, { recursive: true, force: true })
        }
      }
    }
  }
}

it.each(inputs)('removal (during review: $removeDuringReview, projections withdrawn: $stopProjections)', input => {
  const binary = process.env.DSH_TOOL_REMOVAL_LEAN
  if (!binary) throw new Error('DSH_TOOL_REMOVAL_LEAN is required')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeRemoval)
}, 95_000)
