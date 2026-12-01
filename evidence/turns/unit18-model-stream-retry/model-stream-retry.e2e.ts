import { pathToFileURL } from 'node:url'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { createServer, type ServerResponse } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setTimeout as delay } from 'node:timers/promises'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import type { AnonymousUserId } from '@deepseek-ai/dsh-anonymous-user-id'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { StreamChunk } from '@deepseek-ai/dsh-llm'
import type {} from '@deepseek-ai/dsh-llm-retry'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { DeepSeekAdapter } from '../../../../packages/llm/llm-deepseek/src/adapter.ts'
import { resolveAdapterOptions } from '../../../../packages/llm/llm-deepseek/src/config.ts'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'

const provider = 'unit18-loopback'
const model = 'unit18-messages'
const prompt = 'UNIT18_PROMPT Write the prescribed temporary markers.'
const done = 'UNIT18_RETRY_COMPLETE'
const cappedText = 'UNIT18_OUTPUT_BEFORE_LIMIT'
const effects = 'unit18-effects.txt'
const badFile = 'unit18-rejected-effects.txt'
const waitBeforeRetry = 4_000
const limit = 16_000
const seedId = 'unit18-seed'
const recoveredId = 'unit18-recovered'
const prefix = (index: number) => `UNIT18_TENTATIVE_${index + 1}`

type Response = 'recoverDouble' | 'seed' | 'drop' | 'recover' | 'final' | 'hold' | 'cap'

const cases = [
  { name: 'duplicate stop frames for one recovered tool batch', scenario: 'initialRetry', plan: ['drop', 'recoverDouble', 'final'] },
  { name: 'retry resumes the initial step', scenario: 'initialRetry', plan: ['drop', 'recover', 'final'] },
  { name: 'retry preserves a completed tool', scenario: 'laterRetry', plan: ['seed', 'drop', 'recover', 'final'] },
  { name: 'retry exhaustion closes the turn', scenario: 'exhausted', plan: ['seed', 'drop', 'drop'] },
  { name: 'Stop cancels a scheduled retry', scenario: 'stopBackoff', plan: ['seed', 'drop'] },
  { name: 'Stop closes an active provider stream', scenario: 'stopStream', plan: ['seed', 'hold'] },
  { name: 'output limit drops all tool blocks', scenario: 'truncated', plan: ['seed', 'cap'] },
] as const satisfies readonly { name: string; scenario: string; plan: readonly Response[] }[]

type Case = typeof cases[number]
// smh may ask for a subset of the cases; the observation is compared by smh.
const inputs = (requestedInputs() as Pick<Case, 'scenario' | 'plan'>[] | undefined)
  ?? cases.map(({ scenario, plan }) => ({ scenario, plan }))

const failedIds = (index: number) => ({
  complete: `unit18-uncommitted-${index + 1}`,
  partial: `unit18-incomplete-${index + 1}`,
})

type WireBlock = { type: string; text?: string; id?: string; tool_use_id?: string }
type RequestBody = {
  tools?: { name: string }[]
  messages?: { role: string; content: WireBlock[] }[]
}

function mainHistory(body: RequestBody) {
  const messages = body.messages ?? []
  const users = messages.filter(message => message.role === 'user').flatMap(message => message.content)
  const assistant = messages.filter(message => message.role === 'assistant').flatMap(message => message.content)
  return {
    userCopies: users.filter(block => block.type === 'text' && block.text === prompt).length,
    toolsInHistory: assistant.flatMap(block => block.type === 'tool_use' && block.id ? [block.id] : []),
    resultsInHistory: users.flatMap(block => block.type === 'tool_result' && block.tool_use_id ? [block.tool_use_id] : []),
    tentativeTexts: assistant.filter(block => block.type === 'text' && block.text?.startsWith('UNIT18_TENTATIVE_')).length,
  }
}

function frame(...events: object[]): string {
  return events.map(event => `data: ${JSON.stringify(event)}\n\n`).join('')
}

function start(index: number): string {
  return frame({
    type: 'message_start',
    message: { id: `unit18-response-${index}`, model, usage: { input_tokens: 23, output_tokens: 0 } },
  })
}

function textBlock(index: number, text: string): string {
  return frame(
    { type: 'content_block_start', index, content_block: { type: 'text', text } },
    { type: 'content_block_stop', index },
  )
}

function toolBlock(index: number, id: string, label: string, file: string): string {
  const input = { command: `printf '%s\\n' ${label} >> ${file}`, description: `Write the ${label} fixture marker` }
  return frame(
    { type: 'content_block_start', index, content_block: { type: 'tool_use', id, name: 'bash', input: {} } },
    { type: 'content_block_delta', index, delta: { type: 'input_json_delta', partial_json: JSON.stringify(input) } },
    { type: 'content_block_stop', index },
  )
}

function finish(stop_reason: 'tool_use' | 'end_turn' | 'max_tokens'): string {
  return frame(
    { type: 'message_delta', delta: { stop_reason }, usage: { output_tokens: 8 } },
    { type: 'message_stop' },
  )
}

function tentativeBatch(index: number, capped: boolean) {
  const ids = failedIds(index)
  return start(index) + textBlock(0, capped ? cappedText : prefix(index))
    + toolBlock(1, ids.complete, 'bad-complete', badFile)
    + frame(
      { type: 'content_block_start', index: 2, content_block: { type: 'tool_use', id: ids.partial, name: 'bash', input: {} } },
      { type: 'content_block_delta', index: 2, delta: { type: 'input_json_delta', partial_json: '{"command":"printf partial' } },
    )
}

async function listen() {
  const requests: ReturnType<typeof mainHistory>[] = []
  const streams = new Map<number, { response: ServerResponse; closed: boolean; cutByFixture: boolean }>()
  const errors: string[] = []
  const server = createServer(async (request, response) => {
    try {
      if (request.method !== 'POST' || !request.url?.endsWith('/messages')) {
        response.writeHead(404).end()
        return
      }
      expect(request.headers['x-api-key']).toBe('unit18-loopback-fixture')
      request.setEncoding('utf8')
      const chunks: string[] = []
      for await (const chunk of request) chunks.push(String(chunk))
      const body = JSON.parse(chunks.join('')) as RequestBody
      response.writeHead(200, { 'content-type': 'text/event-stream; charset=utf-8', 'cache-control': 'no-cache' })
      if (!body.tools?.some(tool => tool.name === 'bash')) {
        response.end(start(-1) + textBlock(0, 'Model-stream retry test') + finish('end_turn'))
        return
      }
      const index = requests.length
      requests.push(mainHistory(body))
      // Each HTTP request is held independently. Only the event driver below
      // may feed or finish its SSE stream, including ordinary successful steps.
      const stream = { response, closed: false, cutByFixture: false }
      streams.set(index, stream)
      response.on('close', () => { stream.closed = true })
    } catch (error) {
      errors.push(String(error))
      response.destroy()
    }
  })
  await new Promise<void>((resolve, reject) => {
    server.once('error', reject)
    server.listen(0, '127.0.0.1', resolve)
  })
  const address = server.address()
  if (!address || typeof address === 'string') throw new Error('Expected a bound local provider TCP port')
  return {
    baseURL: `http://127.0.0.1:${address.port}`, requests, streams, errors,
    async close() {
      for (const stream of streams.values()) stream.response.destroy()
      const closed = new Promise<void>((resolve, reject) => server.close(error => error ? reject(error) : resolve()))
      server.closeAllConnections()
      await closed
    },
  }
}

async function fileLines(workspace: string, filename: string): Promise<string[]> {
  try {
    return (await readFile(join(workspace, filename), 'utf8')).trimEnd().split('\n')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return []
    throw error
  }
}

function labels(ids: readonly string[]): string[] {
  return ids.map(id => id === seedId ? 'seed' : id === recoveredId ? 'recovered' : id)
}

function say(event: SessionEvent<'assistant/message'>): string[] {
  return event.data.message.content.flatMap(block => block.type === 'text' ? [block.text] : [])
}

async function observe({ scenario, plan }: Pick<Case, 'scenario' | 'plan'>) {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-model-stream-retry-'))
  const service = await listen()
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let failed = false
  let stage = 'preparing the isolated browser and loopback Messages provider'
  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const scaffold = await launchWebScaffold({ extraOverlayPath: overlay })
    host = scaffold
    const retryDelay = waitBeforeRetry
    const options = resolveAdapterOptions({
      baseURL: service.baseURL,
      models: [{ id: model, contextWindow: 128_000, inputModalities: ['text'] }],
      retryPolicy: {
        mode: 'normal', maxRetries: 1, retryableCodes: ['TRANSPORT'],
        backoff: { initialDelayMs: retryDelay, maxDelayMs: retryDelay, jitterRatio: 0 },
      },
    })
    const adapter = new DeepSeekAdapter({
      options: () => options, providerName: 'Unit 18 loopback provider',
      resolveAuth: async () => ({ headers: { 'x-api-key': 'unit18-loopback-fixture' } }),
      resolveUserId: () => brandString<AnonymousUserId>('00000000-0000-4000-8000-000000000018'),
      discoverModels: async route => [{ provider: route, id: model, name: model, contextWindow: 128_000 }],
      prepareExtensions: async () => ({ fields: {}, accept: async () => {} }),
    })
    scaffold.ctx.effect(() => scaffold.ctx.llm.registerAdapter([provider], adapter), 'unit18 real Messages adapter')
    const workspace = join(scaffold.workspaceCwd, 'workspace')
    const liveChunks: StreamChunk[] = []
    const liveEvents: SessionEvent[] = []
    // Observe the transient tool blocks only within their published attempt.
    const pending = new Map<number, [string, boolean]>()
    scaffold.ctx.on('agent/assistant-stream', ({ frame: message }) => {
      if (message.type !== 'chunk') { pending.clear(); return }
      const chunk = message.chunk
      liveChunks.push(chunk)
      if (chunk.type === 'tool-call-delta' && chunk.id) pending.set(chunk.index, [chunk.id, false])
      if (chunk.type === 'block-end' && chunk.block.type === 'tool-call') pending.set(chunk.index, [chunk.block.id, true])
    })
    scaffold.ctx.on('session/event', (_session, event) => { liveEvents.push(event) })

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_MODEL_STREAM_RETRY_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await page.goto(scaffold.authenticatedUrl)
    await connectFreshWorkspace(page, scaffold.workspaceCwd)
    await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).waitFor({ timeout: limit })
    const composer = page.locator('[data-composer-input]').first()
    const settled = scaffold.whenTurnSettled(65_000)
    void settled.catch(() => {})
    const receipt = page.waitForResponse('**/api/session/prompt', { timeout: limit })
    await composer.fill(prompt)
    await composer.press('Enter')
    const reply = await receipt
    expect(await reply.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
    const wire = reply.request().postDataJSON() as { payload: { args: { request: { requestId: string; sessionId: string } } } }
    const { requestId, sessionId } = wire.payload.args.request
    expect(requestId).toBeTruthy()

    stage = 'waiting for complete and partial tool blocks before ending each unfinished stream'
    let observedBatches = 0
    let cancelClosedProvider = false
    let retryDue: number | undefined
    async function stop() {
      const cancelled = page.waitForResponse('**/api/session/cancel', { timeout: limit })
      await page.getByRole('button', { name: 'Stop generating', exact: true }).click()
      const command = await cancelled
      expect(command.request().postDataJSON()).toMatchObject({ payload: { args: { request: { sessionId } } } })
      expect(await command.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
    }
    // A drop is the same stimulus on both attempts. Only the runtime retry
    // budget determines whether it schedules another attempt or ends the turn.
    type Op = 'recoverDouble' | 'open' | 'seed' | 'recover' | 'tentative' | 'tentativeCapped' | 'drop' | 'retry' | 'finish' | 'cap' | 'stopStream' | 'stopBackoff'
    const ops: Op[] = ['open']
    for (const [i, mode] of plan.entries()) {
      if (i > 0 && plan[i - 1] === 'drop') ops.push('retry')
      if (mode === 'drop' || mode === 'hold' || mode === 'cap') {
        ops.push(mode === 'cap' ? 'tentativeCapped' : 'tentative', mode === 'hold' ? 'stopStream' : mode)
      } else ops.push(mode === 'final' ? 'finish' : mode)
    }
    if (scenario === 'stopBackoff') ops.push('stopBackoff')
    // The submitted prompt has not received any provider frames at this point.
    const steps: object[] = []
    const check = (_op: Op, row: object) => { steps.push(structuredClone(row)) }
    {
      let index = 0
      const startedRequest = () => expect.poll(() => service.streams.has(index), { timeout: limit }).toBe(true)
      for (const op of ops) {
        stage = `driving provider event ${op} at attempt ${index + 1}`
        if (op === 'open') await startedRequest()
        else if (op === 'retry') {
          index++
          await startedRequest()
        } else {
          const stream = service.streams.get(index)!
          switch (op) {
            case 'seed':
            case 'recover':
            case 'recoverDouble': {
              const label = op === 'seed' ? 'seed' : 'recovered'
              const id = op === 'seed' ? seedId : recoveredId
              const repeatedStop = op === 'recoverDouble' ? frame({type: 'message_stop'}) : ''
              stream.response.end(start(index) + toolBlock(0, id, label, effects) + finish('tool_use') + repeatedStop)
              index++
              await startedRequest()
              break
            }
            case 'tentative':
            case 'tentativeCapped': {
              const capped = op === 'tentativeCapped'
              stream.response.write(tentativeBatch(index, capped))
              const ids = failedIds(index)
              await expect.poll(() => liveChunks.some(c => c.type === 'block-end' && c.block.type === 'tool-call'
                && c.block.id === ids.complete && c.block.arguments.includes(badFile)), { timeout: limit }).toBe(true)
              await expect.poll(() => liveChunks.some(c => c.type === 'tool-call-delta' && c.id === ids.partial
                && c.argumentsDelta === '{"command":"printf partial'), { timeout: limit }).toBe(true)
              observedBatches++
              expect(stream.closed).toBe(false)
              await page.getByText(capped ? cappedText : prefix(index), { exact: true }).filter({ visible: true }).first().waitFor({ timeout: limit })
              break
            }
            case 'drop': {
              const oldRetries = liveEvents.filter(e => e.type === 'llm/retry').length
              stream.cutByFixture = true
              stream.response.destroy()
              await expect.poll(() => liveEvents.filter(e => e.type === 'llm/retry').length > oldRetries
                || liveEvents.some(e => e.type === 'turn/end'), { timeout: limit, interval: 10 }).toBe(true)
              break
            }
            case 'finish':
              stream.response.end(start(index) + textBlock(0, done) + finish('end_turn'))
              await settled
              break
            case 'cap':
              stream.response.end(frame({ type: 'content_block_stop', index: 2 }) + finish('max_tokens'))
              await settled
              break
            case 'stopBackoff':
              await page.locator('details[data-active="true"]').waitFor({ timeout: limit })
              expect(liveEvents.find(e => e.type === 'llm/retry')?.data.delayMs).toBe(waitBeforeRetry)
              retryDue = Date.now() + waitBeforeRetry
              await stop()
              await settled
              break
            case 'stopStream':
              await stop()
              await expect.poll(() => stream.closed, { timeout: limit }).toBe(true)
              cancelClosedProvider = !stream.cutByFixture && stream.closed
              await settled
              break
          }
        }
        check(op, {
          pending: [...pending.values()],
          requests: service.requests.map(r => ({ userCopies: r.userCopies, tools: labels(r.toolsInHistory),
            results: labels(r.resultsInHistory), tentativeTexts: r.tentativeTexts })),
          users: liveEvents.filter(e => e.type === 'user/message' && e.data.source.kind === 'user').length,
          scheduled: liveEvents.filter(e => e.type === 'llm/retry').length,
          started: liveEvents.filter(e => e.type === 'llm/retry-started').length,
          failed: liveEvents.filter(e => e.type === 'assistant/attempt').length,
          calls: labels(liveEvents.flatMap(e => e.type === 'tool/call' ? [e.data.callId] : [])),
          results: labels(liveEvents.flatMap(e => e.type === 'tool/result' ? [e.data.message.toolCallId] : [])),
          writes: await fileLines(workspace, effects), badWrites: await fileLines(workspace, badFile),
          ends: liveEvents.flatMap(e => e.type !== 'turn/end' ? [] : [e.data.reason.kind === 'error'
            ? `error:${e.data.reason.error.code}` : e.data.reason.kind === 'aborted' ? `aborted:${e.data.reason.reason.kind}` : e.data.reason.kind]),
        })
      }
    }

    stage = 'examining the persisted attempt history and the terminal Web view'
    const settledSession = await settled
    expect(settledSession).toBe(sessionId)
    if (retryDue !== undefined) await delay(Math.max(0, retryDue - Date.now()))
    const record = await readPersistedEvents(scaffold, settledSession)
    const relevant = (events: readonly SessionEvent[]) => events.filter(event =>
      ['user/message', 'assistant/message', 'assistant/attempt', 'tool/call', 'tool/result',
        'turn/start', 'turn/end', 'llm/retry', 'llm/retry-started'].includes(event.type))
    expect(relevant(record)).toEqual(relevant(liveEvents))
    const began = record.filter(event => event.type === 'turn/start')
    const ended = record.filter(event => event.type === 'turn/end')
    expect(began).toHaveLength(1)
    expect(ended).toHaveLength(1)
    expect(ended[0]?.data.turn).toBe(began[0]?.data.turn)
    const reason = ended[0]!.data.reason
    const endReason = reason.kind === 'error' ? `error:${reason.error.code}`
      : reason.kind === 'aborted' ? `aborted:${reason.reason.kind}` : reason.kind
    const users = record.filter((event): event is SessionEvent<'user/message'> =>
      event.type === 'user/message' && event.data.source.kind === 'user',
    )
    expect(users.map(event => event.data.source)).toMatchObject([{ kind: 'user', rpcId: requestId }])

    const fails = record.filter(event => event.type === 'assistant/attempt')
    const messages = record.filter(event => event.type === 'assistant/message')
    const failedIndices = plan.flatMap((mode, index) => mode === 'drop' ? [index] : [])
    const badIds = plan.flatMap((mode, index) => mode === 'drop' || mode === 'cap' || mode === 'hold'
      ? Object.values(failedIds(index)) : [])
    const attemptAudit = fails.length === failedIndices.length && fails.every((event, index) => {
      const chunks = JSON.stringify(event.data.stream)
      const ids = failedIds(failedIndices[index]!)
      return chunks.includes(ids.complete) && chunks.includes(ids.partial) && chunks.includes('TRANSPORT')
    })
    const leakedToolBlock = messages.some(event => event.data.message.content.some(block =>
      block.type === 'tool-call' && badIds.includes(block.id),
    ))
    const assistantText = messages.flatMap(say)
    const retainedFailedText = failedIndices.some(index => assistantText.includes(prefix(index)))
    const tentativeBatchesIsolated = attemptAudit && !leakedToolBlock && !retainedFailedText
    if (scenario === 'stopStream') {
      expect(messages.filter(event => event.data.interrupted).map(event => event.data.message.content))
        .toEqual([[{ type: 'text', text: prefix(1) }]])
    }

    const retries = record.filter(event => event.type === 'llm/retry')
    const retryStarts = record.filter(event => event.type === 'llm/retry-started')
    for (const retry of retries) {
      expect(retry.data).toMatchObject({ provider, mode: 'normal', maxRetries: 1, retry: 1, failure: { code: 'TRANSPORT' } })
      expect(fails.some(attempt => attempt.seq < retry.seq && attempt.data.turn === retry.data.turn
        && attempt.data.step === retry.data.step)).toBe(true)
    }
    for (const start of retryStarts) {
      expect(retries.some(retry => retry.seq < start.seq && retry.data.retryId === start.data.retryId
        && retry.data.step === start.data.step)).toBe(true)
    }

    const terminal = scenario === 'initialRetry' || scenario === 'laterRetry'
      ? page.getByText(done, { exact: true })
      : scenario === 'exhausted'
        ? page.getByRole('status').filter({ hasText: 'This turn failed' })
        : scenario === 'truncated'
          ? page.getByText('Output token limit reached', { exact: true })
          : page.locator('[data-turn-process="1"]').filter({ hasText: 'Stopped' })
    await terminal.waitFor({ timeout: limit })
    await expect.poll(() => page.locator('[data-streaming="true"]:visible').count(), { timeout: limit }).toBe(0)
    for (const index of failedIndices) {
      expect(await page.getByText(prefix(index), { exact: true }).filter({ visible: true }).count()).toBe(0)
    }
    if (scenario === 'stopStream' || scenario === 'truncated') {
      await page.getByText(scenario === 'truncated' ? cappedText : prefix(1), { exact: true }).waitFor({ timeout: limit })
    }
    expect(service.errors).toEqual([])
    expect(service.requests.map(observation => observation.tentativeTexts)).toEqual(plan.map(() => 0))
    expect(consoleWatch.pageErrors).toEqual([])
    const results = record.filter(event => event.type === 'tool/result')
    expect(results.every(event => event.data.message.isError === false && event.seq < ended[0]!.seq)).toBe(true)

    const output = {
      requests: service.requests.map(request => ({
        userCopies: request.userCopies,
        toolsInHistory: labels(request.toolsInHistory),
        resultsInHistory: labels(request.resultsInHistory),
      })),
      retrySteps: retries.map(event => event.data.step),
      startedRetries: retryStarts.length,
      observedBatches,
      failedAttempts: fails.length,
      tentativeBatchesIsolated,
      admittedUsers: users.length,
      calls: labels(record.filter(event => event.type === 'tool/call').map(event => event.data.callId)),
      results: labels(results.map(event => event.data.message.toolCallId)),
      fileWrites: await fileLines(workspace, effects),
      badFileWrites: (await fileLines(workspace, badFile)).length,
      cancelClosedProvider,
      endReason,
      terminalCount: ended.length,
      visiblePromptCopies: await page.getByText(prompt, { exact: true }).filter({ visible: true }).count(),
      visibleCorrectTerminal: await terminal.isVisible(),
    }
    return { steps, ...output }
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    try {
      await browser?.close()
    } finally {
      try {
        await service.close()
      } finally {
        try {
          await host?.close().catch(error => { if (!failed) throw error })
        } finally {
          await rm(fixture, { recursive: true, force: true })
        }
      }
    }
  }
}

it.each(inputs)('Model stream retry $scenario $plan', input => {
  const binary = process.env.DSH_MODEL_STREAM_RETRY_LEAN
  if (!binary) throw new Error('Run this suite through evidence/turns/unit18-model-stream-retry/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observe)
}, 100_000)
