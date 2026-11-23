import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type Route } from 'playwright'
import { expect, it, vi } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type {} from '@deepseek-ai/dsh-attachment'
import type { SessionPromptRequest } from '@deepseek-ai/dsh-api-session-controller/types'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from './support.ts'

const provider = 'unit13-scripted'
const model = 'same-route'
const prompt = 'Append one line to the temporary execution log and report completion.'
const done = 'UNIT13_REQUEST_COMPLETED'
const marker = 'prompt-execution.txt'
const promptPath = '**/api/session/prompt'
const limit = 20_000

type PromptWire = {
  type: 'client-request'
  rpcId: string
  method: 'session/prompt'
  payload: { args: { request: SessionPromptRequest } }
}

type Receipt = {
  result: { ok: true; value: { accepted: true } }
    | { ok: false; error: { code: string } }
}

function* completion(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
  yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

class ScriptedAdapter extends LlmAdapter {
  readonly release = Promise.withResolvers<void>()
  starts = 0

  override async listModels(requestProvider: string) {
    return [{ provider: requestProvider, id: model, name: model }]
  }

  override async resolveModel(requestProvider: string, id: string) {
    return { provider: requestProvider, id, name: id, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    // Every separate admitted prompt generates a fresh append. Suppressing
    // extra tool calls in the fixture itself would hide a duplicate turn.
    const user = options.messages.findLastIndex(message =>
      message.role === 'user' && message.content.some(block => block.type === 'text' && block.text === prompt))
    expect(user).toBeGreaterThanOrEqual(0)
    if (options.messages.slice(user + 1).some(message => message.role === 'tool')) {
      yield* completion(done)
      return
    }
    const number = ++this.starts
    await this.release.promise
    expect(options.tools?.some(schema => schema.name === 'bash')).toBe(true)
    const id = brandString<ToolCallId>(`unit13-call-${number}`)
    const args = JSON.stringify({
      command: `printf '%s\\n' execution >> ${marker}`,
      description: 'Append a line to the temporary execution log',
    })
    yield { type: 'block-start', index: 0, blockType: 'tool-call' }
    yield { type: 'tool-call-delta', index: 0, id, name: 'bash', argumentsDelta: args }
    yield { type: 'block-end', index: 0, block: { type: 'tool-call', id, name: 'bash', arguments: args } }
    yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }
}

/** Send a second authenticated request from the browser, preserving the
 * prompt identity while assigning a new transport RPC identity. */
async function promptFromBrowser(page: Page, wire: PromptWire): Promise<Receipt> {
  return page.evaluate(async request => {
    const response = await fetch('/api/session/prompt', {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify(request),
    })
    if (!response.ok) throw new Error(`prompt HTTP ${response.status}: ${await response.text()}`)
    return await response.json() as Receipt
  }, wire)
}

const scenarios = [
  { name: 'concurrent requests share one requestId', scenario: 'concurrent' },
  { name: 'retry a lost receipt after claim while execution is held', scenario: 'retryRunning' },
  { name: 'retry a lost receipt after the first turn is complete', scenario: 'retryCompleted' },
  { name: 'concurrent requests with different IDs both execute', scenario: 'distinct' },
  { name: 'a rejected attachment cannot enqueue the valid text alone', scenario: 'invalidAttachment' },
] as const

it.each(scenarios)('$name', async ({ scenario }) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-prompt-dedup-proof-'))
  const adapter = new ScriptedAdapter()
  const releaseAdmission = Promise.withResolvers<void>()
  const secondAdmission = Promise.withResolvers<void>()
  const concurrent = scenario === 'concurrent' || scenario === 'distinct'
  const lostReceipt = scenario === 'retryRunning' || scenario === 'retryCompleted'
  let entered = 0
  let firstReceiptLost = false
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  let pendingRoute: Route | undefined
  let duplicate: Promise<Receipt> | undefined
  let receiptSpy: ReturnType<typeof vi.spyOn> | undefined
  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const host = await launchWebScaffold({ extraOverlayPath: overlay })
    scaffold = host
    host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], adapter), 'unit13 scripted LLM adapter')
    if (concurrent) {
      const attachments = host.ctx.attachments
      const prepare = attachments.admitPromptContent.bind(attachments)
      receiptSpy = vi.spyOn(attachments, 'admitPromptContent').mockImplementation(async content => {
        entered++
        await (entered === 1 ? releaseAdmission : secondAdmission).promise
        return prepare(content)
      })
    }

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_PROMPT_DEDUP_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await page.goto(host.authenticatedUrl, { waitUntil: 'load' })
    await connectFreshWorkspace(page, host.workspaceCwd)
    await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).waitFor({ timeout: limit })
    const executionFile = join(host.workspaceCwd, 'workspace', marker)

    async function fileExecutions(): Promise<number> {
      const text = await readFile(executionFile, 'utf8').catch((error: NodeJS.ErrnoException) => {
        if (error.code !== 'ENOENT') throw error
        return ''
      })
      const lines = text.length === 0 ? [] : text.trimEnd().split('\n')
      expect(lines.every(line => line === 'execution')).toBe(true)
      return lines.length
    }

    const capture = Promise.withResolvers<Route>()
    await page.route(promptPath, route => { capture.resolve(route) }, { times: 1 })
    const composer = page.locator('[data-composer-input]').first()
    await composer.fill(prompt)
    await composer.press('Enter')
    const route = await capture.promise
    pendingRoute = route
    const wire = route.request().postDataJSON() as PromptWire
    expect(wire).toMatchObject({
      method: 'session/prompt', type: 'client-request',
      payload: { args: { request: { mode: 'queue', content: [{ type: 'text', text: prompt }] } } },
    })
    const request = wire.payload.args.request
    expect(request.requestId).toBeTruthy()
    const agent = host.ctx.agents.get(request.sessionId)
    if (!agent) throw new Error('Composer submitted for a Session with no live Agent')

    const secondaryId = scenario === 'distinct' ? brandString<SessionPromptRequest['requestId']>(randomUUID()) : request.requestId
    const secondary: PromptWire = {
      ...wire, rpcId: randomUUID(),
      payload: { args: { request: { ...request, requestId: secondaryId } } },
    }
    expect(secondary.rpcId).not.toBe(wire.rpcId)
    const ids = scenario === 'distinct' ? [request.requestId, secondaryId] : [request.requestId]
    const events = () => agent.session.snapshotEvents()
    function insertions() {
      return events().flatMap(event => event.type === 'agent/inbox/spliced' ? event.data.inserted : [])
    }
    function messages() {
      return events().flatMap(event => event.type === 'user/message' && event.data.source.kind === 'user' ? [event.data] : [])
    }
    const accepted = (receipt: Receipt): boolean => {
      if (!receipt.result.ok) return false
      expect(receipt.result.value).toEqual({ accepted: true })
      return true
    }
    const receipts: boolean[] = []
    let simultaneousPreparations = 0
    let beforeRetry: { insertions: number; userMessages: number; fileExecutions: number } | null = null

    const concurrentPlan = lostReceipt ? [] : JSON.parse(execFileSync(process.env.DSH_PROMPT_DEDUP_LEAN!, ['--concurrent-web'], {
      input: JSON.stringify({id:0,input:scenario}) + '\n', encoding:'utf8',
    })).output
    let checkpointIndex = 0
    async function checkpoint() {
      const count = (items: ReturnType<typeof messages>) => ids.map(key =>
        items.filter(item => item.source.kind === 'user' && 'rpcId' in item.source && item.source.rpcId === key).length)
      expect({receipts, insertions:count(insertions()), messages:count(messages()), effects:await fileExecutions()})
        .toEqual(concurrentPlan[checkpointIndex++])
    }

    if (lostReceipt) {
      const plan = scenario === 'retryRunning'
        ? ['dropReceipt', 'retry', 'releaseTool'] : ['dropReceipt', 'releaseTool', 'retry']
      const binary = process.env.DSH_PROMPT_DEDUP_LEAN
      if (!binary) throw new Error('DSH_PROMPT_DEDUP_LEAN is required')
      const prediction = JSON.parse(execFileSync(binary, ['--browser-steps'], {
        input: JSON.stringify({ id: 0, input: plan }) + '\n', encoding: 'utf8', timeout: 3000,
      }))
      expect(prediction.id).toBe(0)
      expect(prediction.output).toHaveLength(plan.length)
      for (const [i, op] of plan.entries()) {
        if (op === 'dropReceipt') {
          const failed = page.waitForEvent('requestfailed', {
            predicate: observed => observed === route.request(), timeout: limit,
          })
          const hostResponse = await route.fetch({ timeout: limit })
          expect(hostResponse.ok()).toBe(true)
          receipts.push(accepted(await hostResponse.json() as Receipt))
          await route.abort('failed')
          pendingRoute = undefined
          firstReceiptLost = (await failed).failure() !== null
          await expect.poll(() => adapter.starts, { timeout: limit }).toBe(1)
        } else if (op === 'releaseTool') {
          adapter.release.resolve()
          await agent.whenIdle()
          await host.ctx.sessions.flush(agent.session)
          await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
        } else {
          beforeRetry = { insertions: insertions().length, userMessages: messages().length, fileExecutions: await fileExecutions() }
          expect(events().filter(e => e.type === 'turn/end')).toHaveLength(scenario === 'retryCompleted' ? 1 : 0)
          receipts.push(accepted(await promptFromBrowser(page, secondary)))
        }
        const successfulResults = events().filter(e => e.type === 'tool/result' && !e.data.message.isError && !e.data.error).length
        expect({ receipts, lost: firstReceiptLost, insertions: insertions().length, messages: messages().length,
          successfulResults, fileExecutions: await fileExecutions() }, `${scenario} step ${i + 1}: ${op}`).toEqual(prediction.output[i])
      }
    } else {
      const returned = page.waitForResponse(result => result.request() === route.request(), { timeout: limit })
      if (scenario === 'invalidAttachment') {
        const invalid = {
          ...wire,
          payload: { args: { request: { ...request, content: [...request.content, { type: 'file', receiptId: randomUUID() }] } } },
        }
        await route.continue({ postData: JSON.stringify(invalid) })
        pendingRoute = undefined
        const receipt = await (await returned).json() as Receipt
        expect(receipt.result).toMatchObject({ ok: false, error: { code: 'session/attachment-invalid' } })
        receipts.push(accepted(receipt))
      } else {
        await route.continue()
        pendingRoute = undefined
        await expect.poll(() => entered).toBe(1)
        duplicate = promptFromBrowser(page, secondary)
        void duplicate.catch(() => {})
        await expect.poll(() => entered, { timeout: limit }).toBe(2)
        simultaneousPreparations = entered
        expect(insertions()).toEqual([])
        await checkpoint()
        releaseAdmission.resolve()
        receipts.push(accepted(await (await returned).json() as Receipt))
        await expect.poll(() => adapter.starts).toBe(1)
        await checkpoint()
        secondAdmission.resolve()
        receipts.push(accepted(await duplicate))
      }
      await checkpoint()
    }

    adapter.release.resolve()
    await agent.whenIdle()
    await host.ctx.sessions.flush(agent.session)
    if (!lostReceipt) { await checkpoint(); expect(checkpointIndex).toBe(concurrentPlan.length) }
    const persisted = await readPersistedEvents(host, request.sessionId)
    const relevant = (log: readonly ReturnType<typeof events>[number][]) => log.filter(event =>
      ['agent/inbox/spliced', 'user/message', 'turn/start', 'turn/end', 'tool/call', 'tool/result'].includes(event.type))
    expect(relevant(persisted)).toEqual(relevant(events()))
    expect(agent.inbox.nextTurn).toEqual([])
    expect(agent.inbox.nextStep).toEqual([])
    const belongsTo = (message: ReturnType<typeof messages>[number], id: SessionPromptRequest['requestId']) =>
      message.source.kind === 'user' && 'rpcId' in message.source && message.source.rpcId === id
    expect(insertions().every(message => ids.some(id => belongsTo(message, id)))).toBe(true)
    expect(messages().every(message => ids.some(id => belongsTo(message, id)))).toBe(true)
    expect(messages().map(message => message.id)).toEqual(insertions().map(message => message.id))
    const toolCalls = events().filter(event => event.type === 'tool/call')
    const results = events().filter(event => event.type === 'tool/result')
    expect(toolCalls.every(event => event.data.name === 'bash')).toBe(true)
    expect(toolCalls.map(event => event.data.callId)).toEqual(results.map(event => event.data.message.toolCallId))
    expect(adapter.starts).toBe(toolCalls.length)
    expect(consoleWatch.pageErrors).toEqual([])

    const labels = page.getByText(done, { exact: true })
    const expectedVisible = scenario === 'invalidAttachment' ? 0 : ids.length
    await expect.poll(() => labels.count(), { timeout: limit }).toBe(expectedVisible)
    const output = {
      receipts, simultaneousPreparations, firstReceiptLost, beforeRetry,
      insertions: ids.map(id => insertions().filter(message => belongsTo(message, id)).length),
      userMessages: ids.map(id => messages().filter(message => belongsTo(message, id)).length),
      turnStarts: events().filter(event => event.type === 'turn/start').length,
      completedTurns: events().filter(event => event.type === 'turn/end' && event.data.reason.kind === 'completed').length,
      toolCalls: toolCalls.length,
      successfulResults: results.filter(event => event.data.message.isError !== true && event.data.error === undefined).length,
      fileExecutions: await fileExecutions(),
      browserResults: await labels.count(),
    }
    const binary = process.env.DSH_PROMPT_DEDUP_LEAN
    if (!binary) throw new Error('DSH_PROMPT_DEDUP_LEAN is required')
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: scenario, output }) + '\n',
      encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } finally {
    secondAdmission.resolve()
    releaseAdmission.resolve()
    adapter.release.resolve()
    await pendingRoute?.abort('failed').catch(() => {})
    await duplicate?.catch(() => {})
    receiptSpy?.mockRestore()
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
}, 90_000)
