import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Route } from 'playwright'
import { expect, it } from 'vitest'
import type { Agent } from '@deepseek-ai/dsh-agent'
import type { SessionUpdateQueueRequest } from '@deepseek-ai/dsh-api-session-controller/types'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type MessageId, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from './support.ts'

const provider = 'unit14-scripted'
const model = 'same-route'
const prompts = {
  lead: 'UNIT14_BEGIN',
  original: 'UNIT14_TARGET_ORIGINAL',
  edited: 'UNIT14_TARGET_EDITED',
  'next-one': 'UNIT14_FOLLOWING_ONE',
  'next-two': 'UNIT14_FOLLOWING_TWO',
} as const
type Label = keyof typeof prompts
const labels = Object.keys(prompts) as Label[]
const marker = 'queue-effects.txt'
const limit = 18_000

function labelOf(message: { role: string; content: readonly { type: string; text?: string }[] }): Label | undefined {
  if (message.role !== 'user') return undefined
  return labels.find(label => message.content.some(block => block.type === 'text' && block.text === prompts[label]))
}

function* completion(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
  yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

class ScriptedAdapter extends LlmAdapter {
  leadEntered = false
  readonly leadRelease = Promise.withResolvers<void>()
  readonly freshModelInput: Label[] = []
  private admitted: Label[] = []
  private lastBatch: Label[] = []
  private nextCall = 0

  override async listModels(requestProvider: string) {
    return [{ provider: requestProvider, id: model, name: model }]
  }

  override async resolveModel(requestProvider: string, id: string) {
    return { provider: requestProvider, id, name: id, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const inHistory = options.messages.flatMap(message => labelOf(message) ?? [])
    expect(inHistory.slice(0, this.admitted.length)).toEqual(this.admitted)
    const fresh = inHistory.slice(this.admitted.length)
    this.admitted = inHistory
    if (fresh.includes('lead')) {
      expect(fresh).toEqual(['lead'])
      this.leadEntered = true
      await this.leadRelease.promise
      yield* completion('UNIT14_OPENING_TURN_REPLY')
      return
    }
    if (fresh.length === 0) {
      expect(this.lastBatch.length).toBeGreaterThan(0)
      yield* completion(this.lastBatch.map(label => `UNIT14_PROCESSED_${label}`).join('\n'))
      return
    }

    this.lastBatch = fresh
    this.freshModelInput.push(...fresh)
    expect(options.tools?.some(schema => schema.name === 'bash')).toBe(true)
    for (const [index, label] of fresh.entries()) {
      const id = brandString<ToolCallId>(`unit14-call-${++this.nextCall}`)
      const args = JSON.stringify({
        command: `printf '%s\\n' ${label} >> ${marker}`,
        description: 'Record the queued input in the temporary execution log',
      })
      yield { type: 'block-start', index, blockType: 'tool-call' }
      yield { type: 'tool-call-delta', index, id, name: 'bash', argumentsDelta: args }
      yield { type: 'block-end', index, block: { type: 'tool-call', id, name: 'bash', arguments: args } }
    }
    yield { type: 'usage', usage: { inputTokens: 16, outputTokens: 8 } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }
}

const scenarios = (['edit', 'remove', 'steer'] as const).flatMap(mutation => [false, true].map(claimFirst => ({
  name: `${mutation}: ${claimFirst ? 'claim before mutation' : 'mutation before claim'}`,
  mutation, claimFirst,
})))
type Occurrence = { text: Label; turn: number }

it.each(scenarios)('$name', async ({ mutation, claimFirst }) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-queue-claim-proof-'))
  const binary = process.env.DSH_QUEUE_CLAIM_LEAN
  if (!binary) throw new Error('DSH_QUEUE_CLAIM_LEAN is required')
  const plan = JSON.parse(execFileSync(binary, ['--web'], {
    input: JSON.stringify({id: 1, input: {mutation, claimFirst}}) + '\n', encoding: 'utf8',
  })).output
  const adapter = new ScriptedAdapter()
  const releaseClaim = Promise.withResolvers<void>()
  const claimedMessages: (Occurrence & { id: MessageId })[] = []
  let originalEnteredPreStep = false
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  let pendingRoute: Route | undefined
  let agent: Agent | undefined

  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const host = await launchWebScaffold({ extraOverlayPath: overlay })
    scaffold = host
    host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], adapter), 'unit14 scripted LLM adapter')
    host.ctx.on('agent/inbox/claimed', ({ message, turn }) => {
      const text = labelOf(message)
      if (text !== undefined && text !== 'lead') claimedMessages.push({ id: message.id, text, turn })
    })
    host.ctx.on('agent/pre-step', async (context, next) => {
      const batch = context.messages.map(labelOf)
      if (batch.includes('lead')) agent = context.agent
      if (claimFirst && batch.includes('original')) {
        originalEnteredPreStep = true
        await releaseClaim.promise
      }
      return next()
    })

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_QUEUE_CLAIM_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await page.goto(host.authenticatedUrl, { waitUntil: 'load' })
    await connectFreshWorkspace(page, host.workspaceCwd)
    await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).waitFor({ timeout: limit })

    const composer = page.locator('[data-composer-input]').first()
    async function submit(label: Label): Promise<void> {
      const reply = page.waitForResponse('**/api/session/prompt', { timeout: limit })
      await composer.fill(prompts[label])
      await composer.press('Enter')
      expect(await (await reply).json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
      await expect.poll(() => composer.textContent(), { timeout: limit }).toBe('')
    }

    await submit('lead')
    await expect.poll(() => adapter.leadEntered, { timeout: limit }).toBe(true)
    const live = agent
    if (!live) throw new Error('The browser turn has no live Agent')
    const events = () => live.session.snapshotEvents()
    const pending = () => ({
      turn: live.inbox.nextTurn.map(labelOf),
      step: live.inbox.nextStep.map(labelOf),
    })
    await submit('original')
    await submit('next-one')
    await submit('next-two')
    expect(pending().turn).toEqual(['original', 'next-one', 'next-two'])
    const [target, firstFollower, secondFollower] = live.inbox.nextTurn
    if (!target || !firstFollower || !secondFollower) throw new Error('Initial queue does not have all three messages')
    const identity = new Map([
      ['original', target.id], ['edited', target.id],
      ['next-one', firstFollower.id], ['next-two', secondFollower.id],
    ])
    expect(new Set(identity.values()).size).toBe(3)
    const opened = page.getByRole('button', { name: '3 queued messages', exact: true })
    if (await opened.getAttribute('aria-expanded') !== 'true') await opened.click()
    const row = page.locator('[data-queue-dock] li', { hasText: prompts.original })
    await row.waitFor({ timeout: limit })

    await page.route('**/api/session/updateQueue', route => { pendingRoute = route }, { times: 1 })
    if (mutation === 'edit') {
      await row.getByRole('button', { name: 'Edit queued message' }).click()
      await page.getByRole('textbox', { name: 'Edit queued message' }).fill(prompts.edited)
      await page.getByRole('button', { name: 'Save queued message' }).click()
    } else {
      await row.getByRole('button', { name: mutation === 'remove' ? 'Remove queued message' : 'Steer queued message' }).click()
    }

    await expect.poll(() => pendingRoute !== undefined, { timeout: limit }).toBe(true)
    const route = pendingRoute
    if (!route) throw new Error('The browser did not send the queue action')
    const wire = route.request().postDataJSON() as { payload: { args: { request: SessionUpdateQueueRequest } } }
    expect(wire.payload.args.request).toMatchObject({
      sessionId: live.id,
      itemId: target.id,
      action: mutation === 'edit'
        ? { kind: 'edit', content: [{ type: 'text', text: prompts.edited }] }
        : { kind: mutation },
    })
    if (claimFirst) {
      adapter.leadRelease.resolve()
      // Claim has removed the target from the inbox. Model preparation is
      // held before user/message, so the stale request cannot be confused
      // with a retry after a fully settled turn.
      await expect.poll(() => originalEnteredPreStep, { timeout: limit }).toBe(true)
    }
    const pendingBeforeAction = [...live.inbox.nextTurn, ...live.inbox.nextStep].some(message => message.id === target.id)
    const claimedBeforeAction = claimedMessages.filter(row => row.id === target.id).length
    const admittedBeforeAction = events().filter(event => event.type === 'user/message' && event.data.id === target.id).length

    expect([pendingBeforeAction, claimedBeforeAction, admittedBeforeAction]).toEqual([
      plan.pendingBeforeAction, plan.claimedBeforeAction, plan.admittedBeforeAction,
    ])
    const reply = page.waitForResponse(response => response.request() === route.request(), { timeout: limit })
    await route.continue()
    pendingRoute = undefined
    const received = await (await reply).json() as {
      result: { ok: true; value: { accepted: true } } | { ok: false; error: { code: string } }
    }
    const accepted = received.result.ok
    if (received.result.ok) expect(received.result.value).toEqual({ accepted: true })
    const errorCode = received.result.ok ? null : received.result.error.code
    const afterAction = pending()
    expect([accepted, errorCode, afterAction.turn, afterAction.step]).toEqual([
      plan.accepted, plan.errorCode, plan.nextTurnAfterAction, plan.nextStepAfterAction,
    ])
    for (const message of [...live.inbox.nextTurn, ...live.inbox.nextStep]) {
      expect(message.id).toBe(identity.get(labelOf(message) ?? ''))
    }
    adapter.leadRelease.resolve()
    releaseClaim.resolve()

    await live.whenIdle()
    await host.ctx.sessions.flush(live.session)
    const record = events()
    const persisted = await readPersistedEvents(host, live.id)
    const relevant = (log: readonly SessionEvent[]) => log.filter(event =>
      ['agent/inbox/spliced', 'user/message', 'turn/start', 'turn/end', 'tool/call', 'tool/result'].includes(event.type))
    expect(relevant(persisted)).toEqual(relevant(record))
    expect(pending()).toEqual({ turn: [], step: [] })

    let turn: number | undefined
    let completedTurns = 0
    const admissions: Occurrence[] = []
    for (const event of record) {
      if (event.type === 'turn/start') {
        expect(turn).toBeUndefined()
        turn = event.data.turn
        expect(turn).toBe(completedTurns + 1)
      } else if (event.type === 'turn/end') {
        expect(event.data).toEqual({ turn, reason: { kind: 'completed' } })
        turn = undefined
        completedTurns++
      } else if (event.type === 'user/message' && event.data.source.kind === 'user') {
        const text = labelOf(event.data)
        if (text === 'lead') continue
        expect(text).toBeDefined()
        expect(turn).toBeDefined()
        expect(event.data.id).toBe(identity.get(text!))
        admissions.push({ text: text!, turn: turn! })
      }
    }
    expect(turn).toBeUndefined()
    const toolCalls = record.filter(event => event.type === 'tool/call')
    const toolResults = record.filter(event => event.type === 'tool/result')
    expect(toolCalls.map(event => event.data.callId)).toEqual(toolResults.map(event => event.data.message.toolCallId))
    expect(toolCalls.length).toBe(adapter.freshModelInput.length)
    expect(toolResults.every(event => event.data.message.isError !== true && event.data.error === undefined)).toBe(true)
    expect(consoleWatch.pageErrors).toEqual([])

    const effects = (await readFile(join(host.workspaceCwd, 'workspace', marker), 'utf8')).trimEnd().split('\n')
    const browserResults = page.getByText(/^UNIT14_PROCESSED_/u)
    const expectedCount = mutation === 'remove' && !claimFirst ? 2 : 3
    await expect.poll(() => browserResults.count(), { timeout: limit }).toBe(expectedCount)
    await expect.poll(() => page.locator('[data-queue-dock] li').count(), { timeout: limit }).toBe(0)
    const claims = claimedMessages.map(({ id, text, turn }) => {
      expect(id).toBe(identity.get(text))
      return { text, turn }
    })
    const output = {
      pendingBeforeAction, claimedBeforeAction, admittedBeforeAction, accepted, errorCode,
      nextTurnAfterAction: afterAction.turn, nextStepAfterAction: afterAction.step,
      claims, admissions, freshModelInput: adapter.freshModelInput, effects, completedTurns,
      visibleResults: (await browserResults.allTextContents()).map(text => text.trim().replace(/^UNIT14_PROCESSED_/u, '')),
    }
    expect(output).toEqual(plan)
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: { mutation, claimFirst }, output }) + '\n',
      encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } finally {
    adapter.leadRelease.resolve()
    releaseClaim.resolve()
    await pendingRoute?.abort('failed').catch(() => {})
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
