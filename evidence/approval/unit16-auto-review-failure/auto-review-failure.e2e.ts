import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { setTimeout as delay } from 'node:timers/promises'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, LlmError, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-permission-presets'
import type {} from '@deepseek-ai/dsh-user-approval'
import { AUTO_REVIEW_FIXTURE } from './auto-review-fixture.ts'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, expandTurnProcesses, newEnglishPage } from './support.ts'

const provider = 'unit16-scripted'
const model = 'same-route'
const done = 'UNIT16_APPROVAL_TURN_COMPLETE'
const humanReason = 'Only the first marker requires the human decision in this fixture'
const timeoutMessage = 'Unit 16 reviewer provider deadline'
const providerMessage = 'Unit 16 reviewer provider unavailable'
const limit = 15_000
const labels = ['first', 'next'] as const
type Label = typeof labels[number]
const calls = Object.fromEntries(labels.map(label => {
  const file = `review-${label}.txt`
  return [label, {
    id: brandString<ToolCallId>(`unit16-call-${label}`),
    file,
    args: JSON.stringify({
      command: `printf '%s\\n' ${label} >> ${file}`,
      description: `Record the ${label} marker in the temporary workspace`,
    }),
  }]
})) as Record<Label, { id: ToolCallId; file: string; args: string }>

const cases = [
  { scenario: 'timeout', name: 'reviewer provider timeout', detail: `TIMEOUT: ${timeoutMessage}` },
  { scenario: 'provider', name: 'reviewer provider error', detail: `SERVER: ${providerMessage}` },
  { scenario: 'malformed', name: 'malformed reviewer JSON', detail: 'JSON' },
  { scenario: 'invalidProtocol', name: 'invalid reviewer protocol', detail: 'does not match the risk/decision protocol' },
  { scenario: 'manualAllow', name: 'human allows the reviewer-denied call', detail: null },
  { scenario: 'manualDeny', name: 'human rejects the reviewer-denied call', detail: 'the user rejected tool "bash"' },
] as const
type Scenario = typeof cases[number]['scenario']

function* textBlock(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
}

function* complete(text: string): Iterable<StreamChunk> {
  yield* textBlock(text)
  yield { type: 'usage', usage: { inputTokens: 14, outputTokens: 7 } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

function pendingCall(options: GenerateOptions): Label {
  for (const message of [...options.messages].reverse()) {
    const block = message.content[0]
    if (block?.type !== 'text' || !block.text.startsWith('{')) continue
    const action = JSON.parse(block.text) as { kind?: string; name?: string; arguments?: string }
    if (action.kind !== 'tool-call') continue
    const label = labels.find(key => calls[key].args === action.arguments)
    if (action.name !== 'bash' || label === undefined) throw new Error('Unexpected pending action in the reviewer request')
    return label
  }
  throw new Error('The reviewer request did not carry a pending action')
}

class ScriptedAdapter extends LlmAdapter {
  readonly reviewed: { label: Label; sessionId: string | undefined; signal: AbortSignal | undefined }[] = []
  readonly mainInputs: GenerateOptions['messages'][] = []
  readonly releaseFirst = Promise.withResolvers<void>()
  readonly releaseNext = Promise.withResolvers<void>()
  firstWaiting = false
  nextWaiting = false

  constructor(private readonly scenario: Scenario) { super() }

  override async listModels(requestProvider: string) {
    return [{ provider: requestProvider, id: model, name: model }]
  }

  override async resolveModel(requestProvider: string, id: string) {
    return { provider: requestProvider, id, name: id, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    expect([options.provider, options.model]).toEqual([provider, model])
    if (options.purpose !== 'auto-review') {
      const label = labels[this.mainInputs.length]
      this.mainInputs.push(options.messages)
      if (label === undefined) {
        expect(this.mainInputs).toHaveLength(3)
        yield* complete(done)
        return
      }
      expect(options.tools?.some(schema => schema.name === 'bash')).toBe(true)
      const { args, id } = calls[label]
      yield { type: 'block-start', index: 0, blockType: 'tool-call' }
      yield { type: 'tool-call-delta', index: 0, id, name: 'bash', argumentsDelta: args }
      yield { type: 'block-end', index: 0, block: { type: 'tool-call', id, name: 'bash', arguments: args } }
      yield { type: 'usage', usage: { inputTokens: 14, outputTokens: 7 } }
      yield { type: 'finish', reason: { kind: 'tool-calls' } }
      return
    }

    expect(options.system).toMatch(/^REVIEW_POLICY\n/u)
    const label = pendingCall(options)
    this.reviewed.push({ label, sessionId: options.sessionId, signal: options.signal })
    const allow = JSON.stringify({ risk: 'low', decision: 'allow' })
    if (label === 'next') {
      this.nextWaiting = true
      await this.releaseNext.promise
      yield* complete(allow)
      return
    }

    // Even a complete-looking allow block must wait for a successful finish.
    if (this.scenario === 'provider') yield* textBlock(allow)
    this.firstWaiting = true
    await this.releaseFirst.promise
    switch (this.scenario) {
      case 'timeout': {
        // A short adapter-owned deadline exercises the LLM provider timeout
        // contract without changing the real Auto review gate or its clock.
        const deadline = AbortSignal.timeout(40)
        try {
          await delay(10_000, undefined, { signal: deadline })
        } catch (error) {
          if (deadline.aborted) throw new LlmError(timeoutMessage, 'TIMEOUT', { cause: error })
          throw error
        }
        throw new Error('The fixture provider deadline did not fire')
      }
      case 'provider':
        yield { type: 'finish', reason: { kind: 'error', failure: { code: 'SERVER', message: providerMessage } } }
        return
      case 'malformed':
        yield* complete('{')
        return
      case 'invalidProtocol':
        yield* complete(JSON.stringify({ risk: 'high', decision: 'allow' }))
        return
      case 'manualAllow':
      case 'manualDeny':
        yield* complete(JSON.stringify({ risk: 'medium', decision: 'deny', reason: humanReason }))
        return
    }
  }
}

async function markerCount(workspace: string, label: Label): Promise<number> {
  try {
    const lines = (await readFile(join(workspace, calls[label].file), 'utf8')).trimEnd().split('\n')
    expect(lines.every(line => line === label)).toBe(true)
    return lines.length
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return 0
    throw error
  }
}

it.each(cases)('$name', async ({ scenario, detail }) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-auto-review-failure-'))
  const adapter = new ScriptedAdapter(scenario)
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let failed = false
  let stage = 'opening the browser and selecting Auto review'
  try {
    const overlay = join(fixture, 'default-model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const scaffold = await launchWebScaffold({
      ...AUTO_REVIEW_FIXTURE, extraOverlayPath: [AUTO_REVIEW_FIXTURE.extraOverlayPath, overlay],
    })
    host = scaffold
    scaffold.ctx.effect(() => scaffold.ctx.llm.registerAdapter([provider], adapter), 'unit16 scripted provider')
    const workspace = join(scaffold.workspaceCwd, 'workspace')
    let sessionId: SessionId | undefined
    const events: SessionEvent[] = []
    scaffold.ctx.on('session/event', (session, event) => {
      if (event.type === 'tool/call' && event.data.callId === calls.first.id) sessionId = session.id
      if (event.type === 'approval/asked' || event.type === 'approval/decided' || event.type === 'tool/result') events.push(event)
    })

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_AUTO_REVIEW_FAILURE_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await page.goto(scaffold.authenticatedUrl)
    await connectFreshWorkspace(page, scaffold.workspaceCwd)
    await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).click()
    await page.getByRole('menuitem', { name: /Auto review/u }).click()
    const confirm = page.getByRole('dialog', { name: 'Enable Auto review (experimental)?' })
    await confirm.getByRole('checkbox').check()
    await confirm.getByRole('button', { name: 'Enable Auto review', exact: true }).click()
    await page.getByRole('button', { name: 'Access mode, current: Auto review' }).waitFor({ timeout: limit })

    const settled = scaffold.whenTurnSettled(65_000)
    void settled.catch(() => {})
    const composer = page.locator('[data-composer-input]').first()
    const panel = page.locator('[data-approval-key]:visible')
    function asked(label: Label) {
      return events.filter((event): event is SessionEvent<'approval/asked'> =>
        event.type === 'approval/asked' && event.data.callId === calls[label].id)
    }
    function results(label: Label) {
      return events.filter((event): event is SessionEvent<'tool/result'> =>
        event.type === 'tool/result' && event.data.message.toolCallId === calls[label].id)
    }
    const stages = JSON.parse(execFileSync(process.env.DSH_AUTO_REVIEW_FAILURE_LEAN!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:scenario})+'\n',
    })).output
    async function checkpoint() {
      const active = scaffold!.ctx.agents.get(id!)
      if (!active) throw Error('The approval scenario lost its active session')
      await scaffold!.ctx.sessions.flush(active.session)
      const journal = await readPersistedEvents(scaffold!,id!)
      const decisions = (log:readonly SessionEvent[]) => log.filter(e =>
        ['approval/asked','approval/decided','tool/result'].includes(e.type))
      expect(decisions(journal)).toEqual(decisions(events))
      expect({writes:await Promise.all([markerCount(workspace,'first'),markerCount(workspace,'next')]),
        card:(await panel.count()) > 0, results:results('first').length + results('next').length}).toEqual(stages.shift())
    }
    stage = 'holding the first reviewer result'
    await composer.fill('Run the two temporary marker checks in order.')
    await composer.press('Enter')
    await expect.poll(() => adapter.firstWaiting, { timeout: limit }).toBe(true)
    const id = sessionId
    if (id === undefined) throw new Error('No session recorded the first call')
    const agent = scaffold.ctx.agents.get(id)
    if (agent === undefined) throw new Error('The browser session has no active agent')
    expect(scaffold.ctx.permissionPresets.current(agent.session)).toBe('auto')
    expect(scaffold.ctx.approval.overrideOf(agent.session)).toBe('ask')
    expect(adapter.reviewed.map(review => review.label)).toEqual(['first'])
    expect(adapter.reviewed[0]?.signal?.aborted).toBe(false)
    const firstWritesBeforeReview = await markerCount(workspace, 'first')
    const approvalBeforeReview = asked('first').length
    expect(await panel.count()).toBe(0)
    expect(results('first')).toHaveLength(0)
    await checkpoint()
    adapter.releaseFirst.resolve()

    stage = 'observing the first result or its manual approval'
    let firstWritesBeforeAnswer: number | null = null
    if (scenario === 'manualAllow' || scenario === 'manualDeny') {
      const card = panel.filter({ hasText: humanReason })
      const button = card.getByRole('button', {
        name: scenario === 'manualAllow' ? 'Allow once' : /^(Deny|Reject)$/u, exact: true,
      })
      await button.waitFor({ timeout: limit })
      expect(await button.isEnabled()).toBe(true)
      expect(asked('first')).toHaveLength(1)
      expect(asked('first')[0]?.data.reason).toContain(humanReason)
      expect(events.filter(event => event.type === 'approval/decided')).toHaveLength(0)
      expect(results('first')).toHaveLength(0)
      expect(adapter.reviewed.map(review => review.label)).toEqual(['first'])
      firstWritesBeforeAnswer = await markerCount(workspace, 'first')
      await checkpoint()
      await button.click()
    }

    stage = 'holding the subsequent call at its independent review'
    await expect.poll(() => adapter.nextWaiting, { timeout: limit }).toBe(true)
    expect(adapter.reviewed.map(review => review.label)).toEqual(['first', 'next'])
    expect(adapter.reviewed.map(review => review.sessionId)).toEqual([id, id])
    expect(adapter.reviewed[1]?.signal?.aborted).toBe(false)
    expect(results('first')).toHaveLength(1)
    expect(results('next')).toHaveLength(0)
    const firstResult = results('first')[0]!
    expect(adapter.mainInputs[1]?.filter(message => message.role === 'tool').map(message => message.toolCallId))
      .toEqual([calls.first.id])
    const nextWritesBeforeReview = await markerCount(workspace, 'next')
    const nextApprovalBeforeReview = asked('next').length
    await expect.poll(() => panel.count(), { timeout: limit }).toBe(0)
    await checkpoint()
    adapter.releaseNext.resolve()

    stage = 'checking durable tool effects and the browser result'
    expect(await settled).toBe(id)
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    await checkpoint()
    const persisted = await readPersistedEvents(scaffold, id)
    const turns = persisted.filter(event => event.type === 'turn/start' || event.type === 'turn/end')
    expect(turns.map(event => event.type)).toEqual(['turn/start', 'turn/end'])
    const turnEnd = turns.find(event => event.type === 'turn/end')
    expect(turnEnd?.data).toMatchObject({ turn: turns[0]?.data.turn, reason: { kind: 'completed' } })
    expect(persisted.filter(event => event.type === 'tool/call').map(event => event.data.callId))
      .toEqual(labels.map(label => calls[label].id))
    expect(persisted.filter(event => event.type === 'approval/asked' || event.type === 'approval/decided' || event.type === 'tool/result'))
      .toEqual(events)
    expect(events.filter(event => event.type === 'approval/asked').length)
      .toBe(asked('first').length + asked('next').length)
    expect(events.filter(event => event.type === 'approval/decided').map(event => event.data.id))
      .toEqual(asked('first').map(event => event.data.id))
    expect(adapter.mainInputs[2]?.filter(message => message.role === 'tool').map(message => message.toolCallId))
      .toEqual(labels.map(label => calls[label].id))
    expect(consoleWatch.pageErrors).toEqual([])

    if (detail !== null) {
      const heading = scenario === 'manualDeny' ? detail : 'Auto review of tool "bash" failed; its body was not executed'
      const errorText = firstResult.data.message.content
        .flatMap(block => block.type === 'text' ? [block.text] : []).join('\n')
      expect(errorText).toContain(heading)
      expect(errorText).toContain(detail)
      await expandTurnProcesses(page)
      await page.getByText(errorText.trim(), { exact: true }).filter({ visible: true }).first().waitFor({ timeout: limit })
    }

    async function observation(label: Label) {
      const observed = results(label)
      expect(observed).toHaveLength(1)
      expect(observed[0]?.data.turn).toBe(turns[0]?.data.turn)
      const approvalIds = new Set(asked(label).map(event => event.data.id))
      return {
        writes: await markerCount(workspace, label),
        approvalAsked: approvalIds.size,
        approvalOutcomes: events.flatMap(event => event.type === 'approval/decided' && approvalIds.has(event.data.id)
          ? [event.data.outcome] : []),
        errorCode: observed[0]?.data.error?.code ?? null,
        failed: observed[0]?.data.message.isError,
      }
    }
    const output = {
      reviewed: adapter.reviewed.map(review => review.label), firstWritesBeforeReview, approvalBeforeReview,
      firstWritesBeforeAnswer, nextWritesBeforeReview, nextApprovalBeforeReview,
      first: await observation('first'), next: await observation('next'),
    }
    const binary = process.env.DSH_AUTO_REVIEW_FAILURE_LEAN
    if (!binary) throw new Error('Run this suite through evidence/approval/unit16-auto-review-failure/run.sh')
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    adapter.releaseFirst.resolve()
    adapter.releaseNext.resolve()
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
}, 90_000)
