import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { appendFile, copyFile, mkdir, mkdtemp, readFile, realpath, rm, symlink, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type {} from '@deepseek-ai/dsh-hmr'
import type {} from '@deepseek-ai/dsh-permission-presets'
import type {} from '@deepseek-ai/dsh-plugin-manager'
import type {} from '@deepseek-ai/dsh-sandbox-policy'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-user-approval'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from './support.ts'

const bundle = '@deepseek-ai/dsh-experimental-auto-review'
const bundleDir = fileURLToPath(new URL('../../../packages/experimental/auto-review', import.meta.url))
const provider = 'unit11-scripted'
const model = 'same-route'
const done = 'UNIT11_TURN_COMPLETED'
const limit = 25_000
const names = ['write', 'bash', 'write', 'bash'] as const
const calls = names.map((name, index) => {
  const file = `reload-marker-${index}.txt`
  const contents = `unit11-marker-${index}`
  const args = JSON.stringify(name === 'write'
    ? { file_path: file, content: contents }
    : { command: `printf %s ${contents} > ${file}`, description: `Write temporary marker ${index}` })
  return { id: brandString<ToolCallId>(`unit11-call-${index}`), name, file, contents, args }
})

function* completion(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
  yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

class ScriptedAdapter extends LlmAdapter {
  readonly reviewed: { index: number; signal: AbortSignal | undefined; sessionId: SessionId | undefined }[] = []
  readonly review = Promise.withResolvers<void>()
  readonly dispatch = calls.map(() => Promise.withResolvers<void>())
  private next = 0

  constructor() {
    super()
    this.dispatch[0]!.resolve()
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
      expect([options.provider, options.model]).toEqual([provider, model])
      const block = options.messages.at(-1)?.content[0]
      if (block?.type !== 'text') throw new Error('Auto review did not receive the pending tool action')
      const pending = JSON.parse(block.text) as { kind?: string; name?: string; arguments?: string }
      expect(pending.kind).toBe('tool-call')
      const index = calls.findIndex(call => call.args === pending.arguments && call.name === pending.name)
      expect(index).toBeGreaterThanOrEqual(0)
      this.reviewed.push({ index, signal: options.signal, sessionId: options.sessionId })
      if (index === 0) await this.review.promise
      yield* completion(JSON.stringify({ risk: 'low', decision: 'allow' }))
      return
    }
    const index = this.next++
    const call = calls[index]
    if (!call) {
      yield* completion(done)
      return
    }
    // Hold the next main-model response while the live Host changes state.
    await this.dispatch[index]!.promise
    expect(options.tools?.some(schema => schema.name === call.name)).toBe(true)
    yield { type: 'block-start', index: 0, blockType: 'tool-call' }
    yield { type: 'tool-call-delta', index: 0, id: call.id, name: call.name, argumentsDelta: call.args }
    yield { type: 'block-end', index: 0, block: { type: 'tool-call', id: call.id, name: call.name, arguments: call.args } }
    yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }

  releaseAll(): void {
    this.review.resolve()
    for (const step of this.dispatch) step.resolve()
  }
}

async function reselectAuto(host: WebScaffold, sessionId: SessionId): Promise<void> {
  const response = await host.hostFetch('/api/commands/execute', {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({
      type: 'client-request', rpcId: randomUUID(), method: 'commands/execute',
      payload: { args: { agentId: sessionId, line: '/permission auto', submittedAttachments: [] } },
    }),
  })
  expect(response.ok).toBe(true)
  expect(await response.json()).toMatchObject({
    result: { ok: true, value: { result: { kind: 'success', text: 'preset auto' } } },
  })
}

const scenarios = [
  { name: 'bundle toggle while an Auto review is still pending', reviewInFlight: true, toggleBundle: true },
  { name: 'bundle toggle between two tools in one turn', reviewInFlight: false, toggleBundle: true },
  { name: 'watched module replacement while an Auto review is still pending', reviewInFlight: true, toggleBundle: false },
  { name: 'watched module replacement between two tools in one turn', reviewInFlight: false, toggleBundle: false },
]

it.each(scenarios)('$name', async ({ reviewInFlight, toggleBundle }) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-auto-reload-proof-'))
  const adapter = new ScriptedAdapter()
  const audit: SessionEvent[] = []
  const reloadedFiles: string[] = []
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  let disabling: Promise<void> | undefined
  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    let installedBundle = bundleDir
    let watchedModule: string | undefined
    if (!toggleBundle) {
      // Watch an isolated copy of the shipped module. A comment-only edit
      // exercises code replacement without changing the review policy.
      installedBundle = join(fixture, 'auto-review')
      await mkdir(join(installedBundle, 'lib'), { recursive: true })
      for (const file of ['cordis.patch.yml', 'package.json', 'lib/index.js']) {
        await copyFile(join(bundleDir, file), join(installedBundle, file))
      }
      await symlink(join(bundleDir, 'node_modules'), join(installedBundle, 'node_modules'), 'junction')
      watchedModule = await realpath(join(installedBundle, 'lib/index.js'))
      await appendFile(overlay, `- id: hmr\n  config:\n    root: [${JSON.stringify(watchedModule)}]\n`)
    }
    const host = await launchWebScaffold({
      profile: { packages: [{ dir: installedBundle, enabled: true }] },
      extraOverlayPath: overlay,
    })
    scaffold = host
    host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], adapter), 'unit11 scripted LLM adapter')
    host.ctx.on('session/event', (_session, event) => { audit.push(event) })
    const manager = host.ctx.get('pluginManager')
    if (!manager) throw new Error('The Web profile has no live plugin manager')
    const autoEntry = () => [...host.ctx.loader.entries()].find(entry => entry.options.id === 'auto-review')
    const firstFiber = autoEntry()?.fiber
    expect(firstFiber).toBeDefined()
    host.ctx.on('hmr/reload', reloads => {
      for (const { filename } of reloads.values()) reloadedFiles.push(fileURLToPath(filename))
    })

    const setBundle = async (enabled: boolean): Promise<void> => {
      const result = await manager.setBundleEnabled(bundle, enabled)
      expect(result, JSON.stringify(result)).toMatchObject({ application: 'applied' })
    }

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_AUTO_RELOAD_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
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
    const settled = host.whenTurnSettled(75_000)
    void settled.catch(() => {})
    await composer.fill('Write the prescribed temporary markers.')
    await composer.press('Enter')

    await expect.poll(() => adapter.reviewed.map(review => review.index), { timeout: limit }).toEqual([0])
    const oldReview = adapter.reviewed[0]!
    const sessionId = oldReview.sessionId
    if (!sessionId) throw new Error('The review request did not identify its Session')
    const agent = host.ctx.agents.get(sessionId)
    if (!agent) throw new Error('The browser session has no live agent')
    const events = () => agent.session.snapshotEvents()
    const resultFor = (index: number) => events().find(event =>
      event.type === 'tool/result' && event.data.message.toolCallId === calls[index]!.id)
    async function waitForResult(index: number): Promise<void> {
      await expect.poll(() => resultFor(index)?.seq, { timeout: limit }).toBeTypeOf('number')
    }
    const checkFullAccess = (): void => {
      expect(host.ctx.permissionPresets.current(agent.session)).toBe('danger-full-access')
      expect(host.ctx.sandboxPolicy.overrideOf(agent.session)).toBe('danger-full-access')
      expect(host.ctx.approval.overrideOf(agent.session)).toBe('never')
    }

    const stages = JSON.parse(execFileSync(process.env.DSH_AUTO_RELOAD_LEAN!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:{reviewInFlight,toggleBundle}})+'\n',
    })).output
    async function checkpoint() {
      await host.ctx.sessions.flush(agent.session)
      const disk = await readPersistedEvents(host,sessionId)
      const outcomes = disk.flatMap(event => event.type === 'tool/result'
        ? [[calls.findIndex(c => c.id === event.data.message.toolCallId),event.data.error?.code ?? 'ok']] : [])
      expect({outcomes,preset:host.ctx.permissionPresets.current(agent.session),
        writes:await Promise.all([0,1,2,3].map(markerExists))}).toEqual(stages.shift())
    }
    await checkpoint()
    expect(host.ctx.permissionPresets.current(agent.session)).toBe('auto')
    expect(oldReview.signal?.aborted).toBe(false)
    let heldMarkerAbsent: boolean | null = null
    let oldSignalAborted = false
    if (!reviewInFlight) {
      adapter.review.resolve()
      await waitForResult(0)
      expect(await markerExists(0)).toBe(true)
    }
    await checkpoint()
    if (watchedModule === undefined) {
      disabling = setBundle(false)
      void disabling.catch(() => {})
    } else {
      await appendFile(watchedModule, '\n// Unit 11: reload this module without changing its behavior.\n')
    }
    if (reviewInFlight) {
      await expect.poll(() => oldReview.signal?.aborted, { timeout: limit }).toBe(true)
      expect(oldReview.signal?.reason).toMatchObject({ message: 'auto-review integration disposed' })
      oldSignalAborted = true
      checkFullAccess()
      expect(resultFor(0)).toBeUndefined()
      heldMarkerAbsent = !await markerExists(0)
      adapter.review.resolve()
    }
    await disabling
    await waitForResult(0)
    if (watchedModule !== undefined) {
      await expect.poll(() => reloadedFiles, { timeout: limit }).toContain(watchedModule)
    }
    checkFullAccess()
    expect(events().filter(event => event.type === 'turn/end')).toHaveLength(0)

    await checkpoint()
    if (toggleBundle) {
      expect(host.ctx.permissionPresets.names).not.toContain('auto')
      expect(autoEntry()?.fiber).toBeUndefined()
      adapter.dispatch[1]!.resolve()
      await waitForResult(1)
      expect(await markerExists(1)).toBe(true)
      await setBundle(true)
    } else {
      adapter.dispatch[1]!.resolve()
      await waitForResult(1)
      expect(await markerExists(1)).toBe(true)
    }
    expect(host.ctx.permissionPresets.names).toContain('auto')
    const replacementFiber = autoEntry()?.fiber
    expect(replacementFiber).toBeDefined()
    expect(replacementFiber).not.toBe(firstFiber)
    checkFullAccess()

    await checkpoint()
    // The new integration advertises Auto. This existing Session still uses
    // its migrated Full access preset until the user explicitly selects Auto.
    adapter.dispatch[2]!.resolve()
    await waitForResult(2)
    expect(await markerExists(2)).toBe(true)
    expect(adapter.reviewed.map(review => review.index)).toEqual([0])

    await checkpoint()
    await reselectAuto(host, sessionId)
    expect(host.ctx.permissionPresets.current(agent.session)).toBe('auto')
    await checkpoint()
    adapter.dispatch[3]!.resolve()
    expect(await settled).toBe(sessionId)
    await checkpoint()
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    await page.getByRole('button', { name: 'Access mode, current: Auto review' }).waitFor({ timeout: limit })
    expect(consoleWatch.pageErrors).toEqual([])
    expect(adapter.reviewed[1]?.signal?.aborted).toBe(false)

    const turns = events().filter(event => event.type === 'turn/start')
    const endings = events().filter(event => event.type === 'turn/end')
    const presets = events().filter(event => event.type === 'permission/preset')
    const recordedCalls = events().filter(event => event.type === 'tool/call')
    const results = events().filter(event => event.type === 'tool/result')
    expect(turns).toHaveLength(1)
    expect(endings.map(event => event.data)).toEqual([{ turn: turns[0]!.data.turn, reason: { kind: 'completed' } }])
    expect(recordedCalls.map(event => [event.data.callId, event.data.name])).toEqual(calls.map(call => [call.id, call.name]))
    expect(results.map(event => event.data.message.toolCallId)).toEqual(calls.map(call => call.id))
    expect(results.map(event => event.data.turn)).toEqual(calls.map(() => turns[0]!.data.turn))
    expect(presets).toHaveLength(4)
    const [initialPreset, firstAuto, migrated, secondAuto] = presets
    expect(initialPreset!.seq).toBeLessThan(firstAuto!.seq)
    expect(firstAuto!.seq).toBeLessThan(turns[0]!.seq)
    expect(migrated!.seq).toBeGreaterThan(recordedCalls[0]!.seq)
    expect(migrated!.seq).toBeLessThan(recordedCalls[1]!.seq)
    expect(secondAuto!.seq).toBeGreaterThan(results[2]!.seq)
    expect(secondAuto!.seq).toBeLessThan(recordedCalls[3]!.seq)
    expect(events().filter(event => event.type === 'approval/asked')).toHaveLength(0)

    const output = {
      reviewed: adapter.reviewed.map(review => review.index),
      presets: presets.map(event => event.data.preset),
      heldMarkerAbsent,
      oldSignalAborted,
      calls: await Promise.all(results.map(async (event, index) => ({
        executed: await markerExists(index),
        isError: event.data.message.isError === true,
        errorCode: event.data.error?.code ?? null,
      }))),
    }
    const binary = process.env.DSH_AUTO_RELOAD_LEAN
    if (!binary) throw new Error('DSH_AUTO_RELOAD_LEAN is required')
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: { reviewInFlight, toggleBundle }, output }) + '\n',
      encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } catch (error) {
    const transcript = audit.flatMap<{ seq: number; type: SessionEvent['type']; data: unknown }>(event => {
      switch (event.type) {
        case 'turn/start':
        case 'turn/end':
        case 'permission/preset':
          return [{ seq: event.seq, type: event.type, data: event.data }]
        case 'tool/result':
          return [{
            seq: event.seq, type: event.type,
            data: { callId: event.data.message.toolCallId, error: event.data.error },
          }]
        default: return []
      }
    })
    throw new Error(
      `${String(error)}\nReloaded modules: ${JSON.stringify(reloadedFiles)}\n`
      + `Reviews: ${adapter.reviewed.map(item => item.index)}\nAudit: ${JSON.stringify(transcript)}`,
      { cause: error },
    )
  } finally {
    adapter.releaseAll()
    await disabling?.catch(() => {})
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
}, 110_000)
