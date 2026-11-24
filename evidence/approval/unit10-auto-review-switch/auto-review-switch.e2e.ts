import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-permission-presets'
import type {} from '@deepseek-ai/dsh-user-approval'
import { AUTO_REVIEW_FIXTURE } from './auto-review-fixture.ts'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from './support.ts'

const provider = 'unit10-scripted'
const model = 'same-route'
const names = ['bash', 'write', 'write', 'bash', 'bash', 'bash', 'read', 'bash'] as const
const followups = names.length - 1
const done = 'UNIT10_TURN_COMPLETED'
const justification = 'Approve the initial temporary marker'
const limit = 25_000

const readSource = 2
const markerFile = (index: number) => `auto-marker-${index}.txt`
const calls = names.map((name, index) => {
  const file = markerFile(index)
  const contents = `unit10-marker-${index}`
  let args: string
  switch (name) {
    case 'write':
      args = JSON.stringify({ file_path: file, content: contents })
      break
    case 'read':
      args = JSON.stringify({ file_path: markerFile(readSource) })
      break
    case 'bash':
      args = JSON.stringify({
        command: `printf %s ${contents} > ${file}`,
        description: `Write temporary marker ${index}`,
        ...(index === 0 ? { sandbox_permissions: 'danger-full-access', justification } : {}),
      })
  }
  return { id: brandString<ToolCallId>(`unit10-call-${index}`), name, file, contents, args }
})

function* completion(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
  yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

function latestReviewedCall(options: GenerateOptions): number {
  // The snapshot retains earlier calls. Select the final native action and
  // compare its raw arguments to the exact fixture that produced the call.
  for (const message of [...options.messages].reverse()) {
    const block = message.content[0]
    if (block?.type !== 'text' || !block.text.startsWith('{')) continue
    const entry = JSON.parse(block.text) as { kind?: string; name?: string; arguments?: string }
    if (entry.kind === 'tool-call') {
      const index = calls.findIndex(call => call.args === entry.arguments)
      expect(index).toBeGreaterThanOrEqual(0)
      expect(entry.name).toBe(calls[index]!.name)
      return index
    }
  }
  throw new Error('Auto review did not receive the pending tool action')
}

class ScriptedAdapter extends LlmAdapter {
  readonly reviewed: { index: number; signal: AbortSignal | undefined }[] = []
  readonly release = Promise.withResolvers<void>()
  private next = 0

  constructor(private readonly holdFirstReview: boolean) {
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
      expect([options.provider, options.model]).toEqual([provider, model])
      const index = latestReviewedCall(options)
      this.reviewed.push({ index, signal: options.signal })
      if (this.holdFirstReview && index === 1) await this.release.promise
      yield* completion(JSON.stringify({ risk: 'low', decision: 'allow' }))
      return
    }
    const call = calls[this.next++]
    if (call === undefined) {
      yield* completion(done)
      return
    }
    expect(options.tools?.some(schema => schema.name === call.name)).toBe(true)
    yield { type: 'block-start', index: 0, blockType: 'tool-call' }
    yield { type: 'tool-call-delta', index: 0, id: call.id, name: call.name, argumentsDelta: call.args }
    yield { type: 'block-end', index: 0, block: { type: 'tool-call', id: call.id, name: call.name, arguments: call.args } }
    yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }
}

async function switchToAuto(host: WebScaffold, sessionId: SessionId): Promise<void> {
  // The approval panel takes over the composer. Send the same product command
  // that the picker submits over the authenticated Web API.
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
  { name: 'Workspace Write control with the same initial escalation', switchToAuto: false, holdFirstReview: false, stopDuringReview: false },
  { name: 'switch to Auto while a human approval is pending', switchToAuto: true, holdFirstReview: false, stopDuringReview: false },
  { name: 'switch to Auto and hold the first subsequent review', switchToAuto: true, holdFirstReview: true, stopDuringReview: false },
  { name: 'switch to Auto and explicitly stop while a review is pending', switchToAuto: true, holdFirstReview: true, stopDuringReview: true },
]

it.each(scenarios)('$name', async (scenario) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-auto-switch-proof-'))
  const adapter = new ScriptedAdapter(scenario.holdFirstReview)
  const audit: SessionEvent[] = []
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const host = await launchWebScaffold({
      ...AUTO_REVIEW_FIXTURE,
      extraOverlayPath: [AUTO_REVIEW_FIXTURE.extraOverlayPath, overlay],
    })
    scaffold = host
    host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], adapter), 'unit10 scripted LLM adapter')

    let sessionId: SessionId | undefined
    host.ctx.on('session/event', (session, event) => {
      if (event.type === 'approval/asked' && event.data.callId === calls[0]!.id) sessionId = session.id
      audit.push(event)
    })
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_AUTO_SWITCH_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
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

    const access = page.getByRole('button', { name: 'Access mode, current: Workspace Write' })
    await access.waitFor({ timeout: limit })
    const panel = page.locator('[data-approval-key]:visible')
    const allow = panel.getByRole('button', { name: 'Allow once', exact: true })
    const settled = host.whenTurnSettled(55_000)
    void settled.catch(() => {})
    const composer = page.locator('[data-composer-input]').first()
    await composer.fill('Write the prescribed temporary markers.')
    await composer.press('Enter')
    await allow.waitFor({ timeout: limit })
    expect(await panel.innerText()).toContain(justification)
    const key = await panel.getAttribute('data-approval-key')
    expect(key).toBeTruthy()

    const activeSessionId = sessionId
    if (!activeSessionId) throw new Error('The pending approval was not emitted by a session')
    const agent = host.ctx.agents.get(activeSessionId)
    if (!agent) throw new Error('The browser session has no live agent')
    const events = () => agent.session.snapshotEvents()
    const asked = () => events().filter(event => event.type === 'approval/asked')
    const decided = () => events().filter(event => event.type === 'approval/decided')
    const stages = JSON.parse(execFileSync(process.env.DSH_AUTO_SWITCH_LEAN!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:{...scenario,followups}})+'\n',
    })).output
    async function checkpoint() {
      await host.ctx.sessions.flush(agent.session)
      const disk = await readPersistedEvents(host,activeSessionId)
      const outcomes = disk.flatMap(event => event.type === 'tool/result'
        ? [[calls.findIndex(c => c.id === event.data.message.toolCallId),event.data.error?.code ?? 'ok']] : [])
      expect({outcomes,preset:host.ctx.permissionPresets.current(agent.session),card:(await panel.count()) > 0,
        files:await Promise.all([0,1].map(markerExists))}).toEqual(stages.shift())
    }
    await checkpoint()
    const initial = asked()[0]!
    expect(initial.data.callId).toBe(calls[0]!.id)
    expect(host.ctx.permissionPresets.current(agent.session)).toBe('workspace-write')
    expect(await markerExists(0)).toBe(false)

    if (scenario.switchToAuto) {
      await switchToAuto(host, activeSessionId)
      await expect.poll(() => host.ctx.permissionPresets.current(agent.session), { timeout: limit }).toBe('auto')
    }
    const pendingApprovalPreserved = asked().length === 1 && asked()[0]?.data.id === initial.data.id
      && decided().length === 0 && await panel.getAttribute('data-approval-key') === key && await allow.isEnabled()
    const beforeApprovalExecuted = await markerExists(0)
    expect(pendingApprovalPreserved).toBe(true)
    expect(beforeApprovalExecuted).toBe(false)
    await checkpoint()
    await allow.click()

    let heldReviewExecuted: boolean | null = null
    if (scenario.holdFirstReview) {
      await expect.poll(() => adapter.reviewed.map(review => review.index), { timeout: limit }).toEqual([1])
      expect(adapter.reviewed[0]?.signal?.aborted).toBe(false)
      expect(await markerExists(0)).toBe(true)
      heldReviewExecuted = await markerExists(1)
      expect(heldReviewExecuted).toBe(false)
      expect(events().some(event => event.type === 'tool/result' && event.data.message.toolCallId === calls[1]!.id)).toBe(false)
      await checkpoint()
      if (scenario.stopDuringReview) {
        await page.getByRole('button', { name: 'Stop generating', exact: true }).click()
        await expect.poll(() => adapter.reviewed[0]?.signal?.aborted, { timeout: limit }).toBe(true)
      }
      adapter.release.resolve()
    }

    expect(await settled).toBe(activeSessionId)
    if (!scenario.stopDuringReview) await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    await page.getByRole('button', {
      name: `Access mode, current: ${scenario.switchToAuto ? 'Auto review' : 'Workspace Write'}`,
    }).waitFor({ timeout: limit })
    expect(await panel.count()).toBe(0)
    await checkpoint()
    expect(consoleWatch.pageErrors).toEqual([])

    const started = events().filter(event => event.type === 'turn/start')
    const ended = events().filter(event => event.type === 'turn/end')
    expect(started).toHaveLength(1)
    expect(ended).toHaveLength(1)
    expect(ended[0]!.data).toMatchObject({
      turn: started[0]!.data.turn, reason: { kind: scenario.stopDuringReview ? 'aborted' : 'completed' },
    })
    expect(started[0]!.seq).toBeLessThan(initial.seq)
    const answers = decided()
    expect(answers).toHaveLength(1)
    expect(answers[0]!.data.id).toBe(initial.data.id)
    const switchEvents = events().filter(event => event.type === 'permission/preset' && event.data.preset === 'auto')
    expect(switchEvents).toHaveLength(scenario.switchToAuto ? 1 : 0)
    if (scenario.switchToAuto) {
      expect(switchEvents[0]!.seq).toBeGreaterThan(initial.seq)
      expect(switchEvents[0]!.seq).toBeLessThan(answers[0]!.seq)
    }
    const toolEvents = events().filter(event => event.type === 'tool/call')
    const results = events().filter(event => event.type === 'tool/result')
    const expectedCalls = scenario.stopDuringReview ? calls.slice(0, 2) : calls
    expect(toolEvents.map(event => [event.data.callId, event.data.name])).toEqual(expectedCalls.map(call => [call.id, call.name]))
    expect(results.map(result => result.data.message.toolCallId)).toEqual(expectedCalls.map(call => call.id))
    expect(answers[0]!.seq).toBeLessThan(results[0]!.seq)
    for (const result of results) {
      expect(result.data.turn).toBe(started[0]!.data.turn)
      expect(result.seq).toBeLessThan(ended[0]!.seq)
    }

    const observedCalls = await Promise.all(results.map(async (result, index) => ({
      executed: calls[index]!.name === 'read'
        ? result.data.message.content.some(block => block.type === 'text' && block.text.includes(calls[readSource]!.contents))
        : await markerExists(index),
      isError: result.data.message.isError,
      errorCode: result.data.error?.code ?? null,
    })))
    const output = {
      pendingApprovalPreserved, beforeApprovalExecuted, heldReviewExecuted,
      humanAnswers: answers.map(event => event.data.outcome),
      reviewed: adapter.reviewed.map(review => review.index),
      calls: observedCalls,
    }
    const binary = process.env.DSH_AUTO_SWITCH_LEAN
    if (!binary) throw new Error('DSH_AUTO_SWITCH_LEAN is required')
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: { ...scenario, followups }, output }) + '\n',
      encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } catch (error) {
    const transcript = audit.flatMap(event => {
      switch (event.type) {
        case 'turn/start':
        case 'turn/end':
        case 'permission/preset':
        case 'approval/asked':
        case 'approval/decided':
          return [{ seq: event.seq, type: event.type, data: event.data as unknown }]
        case 'tool/result':
          return [{
            seq: event.seq, type: event.type,
            data: { callId: event.data.message.toolCallId, error: event.data.error },
          }]
        default: return []
      }
    })
    throw new Error(`${String(error)}\nReview requests: ${adapter.reviewed.map(item => item.index)}\nAudit: ${JSON.stringify(transcript)}`, { cause: error })
  } finally {
    adapter.release.resolve()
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
}, 100_000)
