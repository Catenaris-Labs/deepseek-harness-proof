import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type Route, type Request } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-user-approval'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, expandTurnProcesses, newEnglishPage } from './support.ts'

const provider = 'unit17-scripted'
const model = 'same-route'
const prefix = 'UNIT17_ALREADY_VISIBLE'
const lateText = 'UNIT17_LATE_TEXT'
const reason = 'Approve the first stopped-turn test command'
const baselineFile = 'unit17-baseline.txt'
const targetFile = 'unit17-target.txt'
const followerFile = 'unit17-follower.txt'
const readyFile = 'unit17-pid.txt'
const releaseFile = 'unit17-release.txt'
const limit = 16_000

const cases = [
  { name: 'Stop before the held approval reply reaches Host', scenario: 'pendingApproval' },
  { name: 'Stop after approval and before the registered body', scenario: 'beforeDispatch' },
  { name: 'Stop after the real foreground Bash process writes', scenario: 'running' },
  { name: 'Stop while the model has an unfinished text block', scenario: 'lateText' },
  { name: 'Stop before the model finishes its late tool block', scenario: 'lateTool' },
] as const
type Scenario = typeof cases[number]['scenario']

function call(name: string, description: string, command: string, timeoutMs?: number) {
  return {
    id: brandString<ToolCallId>(`unit17-${name}`),
    args: JSON.stringify({ command, description, ...timeoutMs === undefined ? {} : { timeoutMs } }),
  }
}

const baseline = call('baseline', 'Write the baseline marker', `printf '%s\\n' baseline >> ${baselineFile}`)
const target = call('target', 'Write the foreground marker and wait for the fixture', [
  `printf '%s\\n' started >> ${targetFile}`,
  `printf '%s\\n' "$$" > ${readyFile}`,
  `while [ ! -f ${releaseFile} ]; do sleep 0.05; done`,
  `printf '%s\\n' too-late >> ${targetFile}`,
].join('\n'), 60_000)
const follower = call('follower', 'Write the subsequent command marker', `printf '%s\\n' follower >> ${followerFile}`)
const late = call('late', 'Write the late command marker', `printf '%s\\n' late >> ${followerFile}`)

function* toolBlock(value: ReturnType<typeof call>, index: number): Iterable<StreamChunk> {
  yield { type: 'block-start', index, blockType: 'tool-call' }
  yield { type: 'tool-call-delta', index, id: value.id, name: 'bash', argumentsDelta: value.args }
  yield { type: 'block-end', index, block: { type: 'tool-call', id: value.id, name: 'bash', arguments: value.args } }
}

class ScriptedAdapter extends LlmAdapter {
  readonly releaseLate = Promise.withResolvers<void>()
  requests = 0
  secondSignal: AbortSignal | undefined
  waitingForLate = false
  lateAttempt: 'text' | 'tool' | null = null
  lateClosed = false

  constructor(private readonly scenario: Scenario) { super() }

  override async listModels(requestProvider: string) {
    return [{ provider: requestProvider, id: model, name: model }]
  }

  override async resolveModel(requestProvider: string, id: string) {
    return { provider: requestProvider, id, name: id, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    expect(options.tools?.some(tool => tool.name === 'bash')).toBe(true)
    this.requests++
    if (this.requests === 1) {
      yield* toolBlock(baseline, 0)
      yield { type: 'usage', usage: { inputTokens: 14, outputTokens: 7 } }
      yield { type: 'finish', reason: { kind: 'tool-calls' } }
      return
    }
    expect(this.requests).toBe(2)
    this.secondSignal = options.signal
    yield { type: 'block-start', index: 0, blockType: 'text' }
    yield { type: 'text-delta', index: 0, text: prefix }
    if (this.scenario !== 'lateText') {
      yield { type: 'block-end', index: 0, block: { type: 'text', text: prefix } }
    }

    if (this.scenario === 'lateText' || this.scenario === 'lateTool') {
      if (this.scenario === 'lateTool') {
        yield { type: 'block-start', index: 1, blockType: 'tool-call' }
        yield { type: 'tool-call-delta', index: 1, id: late.id, name: 'bash', argumentsDelta: late.args }
      }
      this.waitingForLate = true
      try {
        await this.releaseLate.promise
        this.lateAttempt = this.scenario === 'lateText' ? 'text' : 'tool'
        if (this.scenario === 'lateText') {
          yield { type: 'text-delta', index: 0, text: lateText }
          yield { type: 'block-end', index: 0, block: { type: 'text', text: prefix + lateText } }
        } else {
          yield { type: 'block-end', index: 1, block: { type: 'tool-call', id: late.id, name: 'bash', arguments: late.args } }
        }
        yield { type: 'finish', reason: { kind: this.scenario === 'lateText' ? 'stop' : 'tool-calls' } }
      } finally {
        this.lateClosed = true
      }
      return
    }

    yield* toolBlock(target, 1)
    yield* toolBlock(follower, 2)
    yield { type: 'usage', usage: { inputTokens: 14, outputTokens: 7 } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }
}

const approvalEndpoint = (url: URL) => /\/api\/(?:\$|%24)events\/result$/iu.test(url.pathname)

function approvalResult(request: Request) {
  return (request.postDataJSON() as { payload: { args: {
    clientId: string; eventId: string; outcome: { kind: string; value?: string }
  } } }).payload.args
}

async function readLines(workspace: string, file: string): Promise<string[]> {
  try {
    return (await readFile(join(workspace, file), 'utf8')).trimEnd().split('\n')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return []
    throw error
  }
}

function processExists(pid: number): boolean {
  try {
    process.kill(pid, 0)
    return true
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ESRCH') return false
    throw error
  }
}

async function checkPrefix(page: Page): Promise<boolean> {
  const text = page.getByText(prefix, { exact: true })
  if (!await text.isVisible()) await expandTurnProcesses(page)
  await text.waitFor({ timeout: limit })
  expect(await text.count()).toBe(1)
  return text.isVisible()
}

it.each(cases)('$name', async ({ scenario }) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-stop-boundary-'))
  const adapter = new ScriptedAdapter(scenario)
  const releaseDispatch = Promise.withResolvers<void>()
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let workspace: string | undefined
  let held: { request: Request; route: Route } | undefined
  let failed = false
  let stage = 'opening the Web fixture'
  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const scaffold = await launchWebScaffold({ extraOverlayPath: overlay })
    host = scaffold
    const cwd = join(scaffold.workspaceCwd, 'workspace')
    workspace = cwd
    scaffold.ctx.effect(() => scaffold.ctx.llm.registerAdapter([provider], adapter), 'unit17 scripted provider')
    let sessionId: SessionId | undefined
    let dispatchSignal: AbortSignal | undefined
    let wrapperEntered = false
    // Use the tools pipeline's real approval gate. Native Bash escalation
    // would ask from inside the body, which is the wrong boundary here.
    scaffold.ctx.on('tools/pre-execute', (exec, next) =>
      exec.callId === target.id ? Promise.resolve({ kind: 'ask', reason }) : next(), { prepend: true })
    scaffold.ctx.on('tools/execute', async (exec, next) => {
      if (exec.callId === target.id) {
        dispatchSignal = exec.signal
        wrapperEntered = true
        if (scenario === 'beforeDispatch') await releaseDispatch.promise
      }
      return next()
    }, { prepend: true })

    const audit: SessionEvent[] = []
    const frames: StreamChunk[] = []
    scaffold.ctx.on('agent/assistant-stream', ({ frame }) => {
      if (frame.type === 'chunk') frames.push(frame.chunk)
    })
    scaffold.ctx.on('session/event', (session, event) => {
      if (event.type === 'tool/call' && event.data.callId === baseline.id) sessionId = session.id
      if (['approval/asked', 'approval/decided', 'tool/call', 'tool/result', 'turn/start', 'turn/end'].includes(event.type)) {
        audit.push(event)
      }
    })
    const outcomes = () => audit.flatMap(event => event.type === 'approval/decided' ? [event.data.outcome] : [])

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_STOP_BOUNDARY_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await page.goto(scaffold.authenticatedUrl)
    await connectFreshWorkspace(page, scaffold.workspaceCwd)
    await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).waitFor({ timeout: limit })
    const settled = scaffold.whenTurnSettled(65_000)
    void settled.catch(() => {})
    const composer = page.locator('[data-composer-input]').first()
    const panel = page.locator('[data-approval-key]:visible')
    await composer.fill('Run the prescribed harmless marker checks.')
    await composer.press('Enter')
    const modelCase = scenario === 'lateText' || scenario === 'lateTool'
    let approvedRequest: Request | undefined
    let pid: number | undefined

    stage = 'holding the selected stop boundary'
    if (modelCase) {
      await expect.poll(() => adapter.waitingForLate, { timeout: limit }).toBe(true)
      await page.locator('[data-streaming="true"]').getByText(prefix, { exact: true }).waitFor({ timeout: limit })
    } else {
      const card = panel.filter({ hasText: reason })
      const allow = card.getByRole('button', { name: 'Allow once', exact: true })
      await allow.waitFor({ timeout: limit })
      const asked = audit.filter(event => event.type === 'approval/asked')
      expect(asked.map(event => event.data.callId)).toEqual([target.id])
      expect(outcomes()).toEqual([])
      expect(wrapperEntered).toBe(false)
      if (scenario === 'pendingApproval') {
        await page.route(approvalEndpoint, async route => {
          if (approvalResult(route.request()).outcome.value === 'allowed-once') {
            held = { request: route.request(), route }
          } else {
            await route.continue()
          }
        })
        await allow.click()
        await expect.poll(() => held, { timeout: limit }).toBeDefined()
        if (!held) throw new Error('No real browser approval response was intercepted')
        approvedRequest = held.request
        expect(wrapperEntered).toBe(false)
      } else {
        const receipt = page.waitForResponse(response => approvalEndpoint(new URL(response.url())) &&
          approvalResult(response.request()).outcome.value === 'allowed-once', { timeout: limit })
        await allow.click()
        const approvalAck = await receipt
        approvedRequest = approvalAck.request()
        expect(await approvalAck.json()).toMatchObject({ result: { ok: true } })
        await expect.poll(() => wrapperEntered, { timeout: limit }).toBe(true)
        expect(dispatchSignal?.aborted).toBe(false)
      }
      if (scenario === 'running') {
        await expect.poll(async () => (await readLines(cwd, readyFile))[0], { timeout: limit }).toMatch(/^\d+$/u)
        pid = Number((await readLines(cwd, readyFile))[0])
        expect(pid).toBeGreaterThan(1)
        expect(processExists(pid)).toBe(true)
      }
    }
    const visibleBefore = await checkPrefix(page)
    const baselineBefore = await readLines(cwd, baselineFile)
    const targetBefore = await readLines(cwd, targetFile)
    const beforeApproval = outcomes()
    expect(audit.filter(event => event.type === 'tool/result').map(event => event.data.message.toolCallId))
      .toEqual([baseline.id])
    expect(audit.filter(event => event.type === 'turn/end')).toHaveLength(0)
    expect(await readLines(cwd, followerFile)).toEqual([])
    expect(adapter.secondSignal?.aborted).toBe(false)

    stage = 'clicking Stop and observing Host cancellation'
    const cancel = page.waitForResponse('**/api/session/cancel', { timeout: limit })
    await page.getByRole('button', { name: 'Stop generating', exact: true }).click({ timeout: limit })
    const response = await cancel
    expect(response.request().postDataJSON()).toMatchObject({ payload: { args: { request: { sessionId } } } })
    const cancelAck = await response.json() as { result: { ok: boolean; value?: { accepted: boolean } } }
    const stopAccepted = cancelAck.result.ok && cancelAck.result.value?.accepted === true
    expect(stopAccepted).toBe(true)
    await expect.poll(() => adapter.secondSignal?.aborted, { timeout: limit }).toBe(true)
    expect(adapter.secondSignal?.reason).toMatchObject({ kind: 'user' })
    if (scenario === 'beforeDispatch') {
      expect(dispatchSignal?.aborted).toBe(true)
      expect(audit.filter(event => event.type === 'turn/end')).toHaveLength(0)
      expect(await readLines(cwd, targetFile)).toEqual([])
    }

    stage = 'delivering the delayed result after the stop took effect'
    let lateApprovalDelivered = false
    if (approvedRequest) {
      const args = approvalResult(approvedRequest)
      expect(args.clientId).not.toBe('')
      expect(args.eventId).not.toBe('')
      expect(args.outcome).toEqual({ kind: 'result', value: 'allowed-once' })
      if (scenario === 'pendingApproval') {
        await expect.poll(outcomes, { timeout: limit }).toEqual(['cancelled'])
      }
      // Forward the browser's exact POST with the same live browser context.
      // The in-page fetch may have been cancelled by the Host's withdrawal.
      const lateReply = await page.request.fetch(approvedRequest)
      expect(await lateReply.json()).toMatchObject({ result: { ok: true } })
      lateApprovalDelivered = true
      await held?.route.abort('failed').catch(() => {})
      held = undefined
    }
    if (modelCase) {
      expect(adapter.lateAttempt).toBeNull()
      expect(audit.filter(event => event.type === 'turn/end')).toHaveLength(0)
      adapter.releaseLate.resolve()
      await expect.poll(() => adapter.lateClosed, { timeout: limit }).toBe(true)
    }
    releaseDispatch.resolve()

    stage = 'verifying the process, durable log, and stopped Web view'
    const id = await settled
    expect(id).toBe(sessionId)
    const persisted = await readPersistedEvents(scaffold, id)
    const relevant = (log: readonly SessionEvent[]) => log.filter(event =>
      ['approval/asked', 'approval/decided', 'tool/call', 'tool/result', 'turn/start', 'turn/end'].includes(event.type))
    expect(relevant(persisted)).toEqual(audit)
    const requests = persisted.filter(event => event.type === 'approval/asked')
    const decisions = persisted.filter(event => event.type === 'approval/decided')
    expect(requests.map(event => event.data.callId)).toEqual(modelCase ? [] : [target.id])
    expect(decisions.map(event => event.data.id)).toEqual(requests.map(event => event.data.id))
    const started = persisted.filter(event => event.type === 'turn/start')
    const ended = persisted.filter(event => event.type === 'turn/end')
    expect(started).toHaveLength(1)
    expect(ended).toHaveLength(1)
    const end = ended[0]!
    expect(end.data.turn).toBe(started[0]?.data.turn)
    const endKind = end.data.reason.kind
    const endCause = end.data.reason.kind === 'aborted' ? end.data.reason.reason.kind : ''
    const result = persisted.filter(event => event.type === 'tool/result')
    expect(result.map(event => event.data.message.toolCallId)).toEqual(
      modelCase ? [baseline.id] : [baseline.id, target.id, follower.id],
    )
    expect(result.every(event => event.seq < end.seq)).toBe(true)
    expect(result[0]?.data.message.isError).toBe(false)
    const callResult = (callId: ToolCallId) => result.find(event => event.data.message.toolCallId === callId)?.data.error?.code ?? null
    const toolCode = callResult(target.id)
    const followerCode = callResult(follower.id)
    expect(persisted.filter(event => event.type === 'tool/call').map(event => event.data.callId))
      .toEqual(result.map(event => event.data.message.toolCallId))
    const assistant = persisted.filter(event => event.type === 'assistant/message')
    const assistantText = assistant.flatMap(event => event.data.message.content.flatMap(block =>
      block.type === 'text' ? [block.text] : [],
    ))
    const interrupted = assistant.some(event => event.data.interrupted === true)
    expect(assistant.some(event => event.data.message.content.some(block =>
      block.type === 'tool-call' && block.id === late.id,
    ))).toBe(false)
    expect(JSON.stringify(frames)).not.toContain(lateText)
    if (scenario === 'lateTool') {
      expect(frames.some(chunk => chunk.type === 'block-end' && chunk.block.type === 'tool-call' && chunk.block.id === late.id)).toBe(false)
    }
    let processGone: boolean | null = null
    if (pid !== undefined) {
      const startedPid = pid
      await expect.poll(() => processExists(startedPid), { timeout: limit }).toBe(false)
      processGone = true
    }
    // Even if a broken cancellation had left the command waiting, opening
    // this gate would permit its second append. The real process is gone.
    await writeFile(join(cwd, releaseFile), 'release\n')
    const processSummary = page.locator(`[data-turn-process="${end.data.turn}"]`)
    await expect.poll(() => processSummary.innerText(), { timeout: limit }).toContain('Stopped')
    const visibleAfter = await checkPrefix(page)
    expect(await page.getByText(lateText, { exact: false }).count()).toBe(0)
    expect(await panel.count()).toBe(0)
    await page.reload()
    await expect.poll(() => processSummary.innerText(), { timeout: limit }).toContain('Stopped')
    const visibleAfterReload = await checkPrefix(page)
    expect(await page.getByText(lateText, { exact: false }).count()).toBe(0)
    expect(await panel.count()).toBe(0)
    expect(consoleWatch.pageErrors).toEqual([])

    const output = {
      beforeApproval, afterApproval: outcomes(), baselineBefore, baselineAfter: await readLines(cwd, baselineFile),
      targetBefore, targetAfter: await readLines(cwd, targetFile), followerWrites: (await readLines(cwd, followerFile)).length,
      toolCode, followerCode, processGone, lateApprovalDelivered, lateModelAttempt: adapter.lateAttempt,
      interrupted, visibleBefore, visibleAfter, visibleAfterReload, assistantText,
      modelCalls: adapter.requests, stopAccepted, endKind, endCause, endings: ended.length,
    }
    const binary = process.env.DSH_STOP_BOUNDARY_LEAN
    if (!binary) throw new Error('Run this suite through unit17-stop-boundary/run.sh')
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    releaseDispatch.resolve()
    adapter.releaseLate.resolve()
    await held?.route.abort('failed').catch(() => {})
    if (workspace !== undefined) await writeFile(join(workspace, releaseFile), 'cleanup\n').catch(() => {})
    try {
      await browser?.close()
    } finally {
      try {
        await host?.close().catch(error => { if (!failed) throw error })
      } finally {
        await rm(fixture, { recursive: true, force: true })
      }
    }
  }
}, 100_000)
