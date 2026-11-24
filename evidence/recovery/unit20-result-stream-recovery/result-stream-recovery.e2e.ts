import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type WebSocketRoute } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionFollowFrame } from '@deepseek-ai/dsh-api-session-controller/types'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, expandTurnProcesses, newEnglishPage, revealNavigationDrawer } from './support.ts'

const provider = 'unit20-scripted'
const model = 'unit20-marker-model'
const limit = 17_000
const aPrompt = 'U20_A_USER'
const bPrompt = 'U20_B_USER'
const head = 'U20_A_HEAD'
const middle = 'U20_A_MIDDLE'
const tail = 'U20_A_TAIL'
const bFinal = 'U20_B_FINAL'
const effects = 'u20-effects.txt'
const markers = (value: string) => value.match(/\bU20_[AB]_(?:USER|HEAD|MIDDLE|TAIL|FINAL|RESULT_[12])\b/gu) ?? []

const cases = [
  { name: 'reconnect restores a missed reply increment', lane: 'reply', transition: 'reconnect', ending: 'complete' },
  { name: 'full reload restores a missed reply increment', lane: 'reply', transition: 'reload', ending: 'complete' },
  { name: 'changing sessions during a reply keeps each transcript separate', lane: 'reply', transition: 'switchSession', ending: 'complete' },
  { name: 'reconnect restores a missed tool result', lane: 'tool', transition: 'reconnect', ending: 'complete' },
  { name: 'full reload restores a missed tool result', lane: 'tool', transition: 'reload', ending: 'complete' },
  { name: 'changing sessions during tool execution keeps the arriving result separate', lane: 'tool', transition: 'switchSession', ending: 'complete' },
  { name: 'a reconnected live reply that fails retires the transient text', lane: 'reply', transition: 'reconnect', ending: 'fail' },
  { name: 'a reloaded live reply that is stopped preserves only the interrupted prefix', lane: 'reply', transition: 'reload', ending: 'cancel' },
] as const
type Scenario = typeof cases[number]
type Side = 'a' | 'b'

function call(side: Side, ordinal: number) {
  return {
    id: brandString<ToolCallId>(`u20-${side}-tool${ordinal}`),
    args: JSON.stringify({
      command: `printf '%s%s\\n' U20_${side.toUpperCase()}_ RESULT_${ordinal}; printf '%s\\n' ${side}${ordinal} >> ${effects}`,
      description: `Record fixture result ${side} ${ordinal}`,
    }),
  }
}

function* textStart(value: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text: value }
}

function* finish(reason: 'stop' | 'tool-calls'): Iterable<StreamChunk> {
  yield { type: 'usage', usage: { inputTokens: 14, outputTokens: 7 } }
  yield { type: 'finish', reason: { kind: reason } }
}

class ScriptedAdapter extends LlmAdapter {
  readonly allowMiddle = Promise.withResolvers<void>()
  readonly allowSettlement = Promise.withResolvers<void>()
  readonly attempts = { a: 0, b: 0 }
  aSignal: AbortSignal | undefined

  constructor(private readonly scenario: Scenario) { super() }

  override async listModels(route: string) { return [{ provider: route, id: model, name: model }] }
  override async resolveModel(route: string, name: string) {
    return { provider: route, id: name, name, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const prompts = options.messages.filter(message => message.role === 'user')
      .flatMap(message => message.content).flatMap(block => block.type === 'text' ? [block.text] : [])
    const side = prompts.includes(aPrompt) ? 'a' : prompts.includes(bPrompt) ? 'b' : undefined
    if (!side) throw new Error('No fixture user message was found in the model request')
    expect(prompts.includes(aPrompt) && prompts.includes(bPrompt)).toBe(false)
    const ordinal = ++this.attempts[side]
    if (ordinal === 1) {
      expect(options.tools?.some(schema => schema.name === 'bash')).toBe(true)
      const count = side === 'a' && this.scenario.lane === 'tool' ? 2 : 1
      for (let index = 0; index < count; index++) {
        const tool = call(side, index + 1)
        yield { type: 'block-start', index, blockType: 'tool-call' }
        yield { type: 'tool-call-delta', index, id: tool.id, name: 'bash', argumentsDelta: tool.args }
        yield { type: 'block-end', index, block: { type: 'tool-call', id: tool.id, name: 'bash', arguments: tool.args } }
      }
      yield* finish('tool-calls')
      return
    }
    if (ordinal !== 2) throw new Error('Unexpected additional model attempt')
    const results = options.messages.filter(message => message.role === 'tool').map(message => message.toolCallId)
    expect(results).toEqual(side === 'a' && this.scenario.lane === 'tool' ? [call('a', 1).id, call('a', 2).id] : [call(side, 1).id])
    if (side === 'b') {
      yield* textStart(bFinal)
      yield { type: 'block-end', index: 0, block: { type: 'text', text: bFinal } }
      yield* finish('stop')
      return
    }

    this.aSignal = options.signal
    if (this.scenario.lane === 'tool') {
      await this.allowSettlement.promise
      yield* textStart(head)
      yield { type: 'text-delta', index: 0, text: ` ${middle}` }
    } else {
      yield* textStart(head)
      await this.allowMiddle.promise
      yield { type: 'text-delta', index: 0, text: ` ${middle}` }
      await this.allowSettlement.promise
    }
    if (this.scenario.ending === 'fail') {
      yield { type: 'finish', reason: { kind: 'error', failure: { code: 'AUTH', message: 'Unit 20 fixture provider failure' } } }
      return
    }
    yield { type: 'text-delta', index: 0, text: ` ${tail}` }
    yield { type: 'block-end', index: 0, block: { type: 'text', text: `${head} ${middle} ${tail}` } }
    yield* finish('stop')
  }
}

type Socket = { client: WebSocketRoute; server: WebSocketRoute; retired: boolean }
type Follow = { sessionId: SessionId; socket: Socket; frames: SessionFollowFrame[] }
type Held = { follow: Follow; value: SessionFollowFrame }

async function watchFollow(page: Page) {
  const follows: Follow[] = []
  let held: Held | undefined
  let arm: ((follow: Follow, value: SessionFollowFrame) => boolean) | undefined
  await page.routeWebSocket('**/api/remote.mux', client => {
    const server = client.connectToServer()
    const socket: Socket = { client, server, retired: false }
    const byId = new Map<string, Follow>()
    client.onMessage(raw => {
      const frame = JSON.parse(String(raw)) as {
        type: string; streamId: string; endpoint?: string
        payload?: { args: { request: { address: { kind: string; sessionId?: SessionId }; assistantStream?: boolean } } }
      }
      if (frame.type === 'open' && frame.endpoint === 'session/follow') {
        const request = frame.payload?.args.request
        if (request?.address.kind === 'session' && request.address.sessionId !== undefined) {
          expect(request.assistantStream).toBe(true)
          const follow: Follow = { sessionId: request.address.sessionId, socket, frames: [] }
          byId.set(frame.streamId, follow)
          follows.push(follow)
        }
      }
      if (!socket.retired) server.send(raw)
    })
    server.onMessage(raw => {
      if (socket.retired) return
      const frame = JSON.parse(String(raw)) as { type: string; streamId: string; value: SessionFollowFrame }
      const follow = frame.type === 'item' ? byId.get(frame.streamId) : undefined
      if (follow !== undefined) {
        if (held?.follow === follow) return
        if (arm?.(follow, frame.value)) {
          held = { follow, value: frame.value }
          arm = undefined
          return
        }
        follow.frames.push(frame.value)
      }
      client.send(raw)
    })
  })
  return {
    follows,
    get held() { return held },
    dropNextBy(predicate: (follow: Follow, value: SessionFollowFrame) => boolean) { arm = predicate },
    async disconnect(previous: Follow) {
      previous.socket.retired = true
      await Promise.all([
        previous.socket.client.close({ code: 1012, reason: 'Lost fixture carrier' }),
        previous.socket.server.close({ code: 1012, reason: 'Lost fixture carrier' }),
      ])
    },
  }
}

async function submit(page: Page, prompt: string): Promise<SessionId> {
  const receipt = page.waitForResponse('**/api/session/prompt', { timeout: limit })
  const input = page.locator('[data-composer-input]').first()
  await input.fill(prompt)
  await input.press('Enter')
  const reply = await receipt
  expect(await reply.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
  const request = reply.request().postDataJSON() as { payload: { args: { request: { sessionId: SessionId } } } }
  return request.payload.args.request.sessionId
}

function flow(page: Page) { return page.locator('[data-chat-flow]:visible').first() }
function visibleLive(page: Page) { return flow(page).locator('[data-streaming="true"]:visible:not([inert] *)') }

function isResult(value: SessionFollowFrame, callId: ToolCallId): boolean {
  return value.type === 'event' && value.event.type === 'tool/result'
    && (value.event.data as { message?: { toolCallId?: string } }).message?.toolCallId === callId
}

function diskMarkers(events: readonly SessionEvent[]): string[] {
  return events.flatMap(event => {
    if (event.type === 'user/message' && event.data.source.kind === 'user') {
      return event.data.content.flatMap(block => block.type === 'text' ? markers(block.text) : [])
    }
    if (event.type === 'assistant/message' || event.type === 'tool/result') {
      return event.data.message.content.flatMap(block => block.type === 'text' ? markers(block.text) : [])
    }
    return []
  })
}

async function shownMarkers(page: Page) { return markers(await flow(page).innerText()) }

async function expandTool(page: Page, callId: ToolCallId, result: string) {
  const tool = flow(page).locator(`[data-chat-call-id="${callId}"]`)
  if (!await tool.isVisible()) {
    await expandTurnProcesses(page)
    if (!await tool.isVisible()) await expandTurnProcesses(page)
  }
  const control = tool.locator('[data-sample="bash"]')
  await control.waitFor({ timeout: limit })
  if (await control.getAttribute('aria-expanded') !== 'true') await control.click()
  await tool.locator('[data-terminal-output]').getByText(result, { exact: true }).waitFor({ timeout: limit })
}

function expectJournal(follow: Follow, disk: readonly SessionEvent[]) {
  const snapshot = follow.frames.find(frame => frame.type === 'snapshot')
  if (!snapshot) throw new Error('No follow opening was received')
  expect(snapshot.header.id).toBe(follow.sessionId)
  expect(snapshot.hasMore).toBe(false)
  const wire = follow.frames.flatMap(frame => frame.type === 'snapshot' ? frame.records.map(record => record.event)
    : frame.type === 'event' ? [frame.event] : [])
  expect(wire.slice(0, disk.length)).toEqual(disk)
  expect(wire.filter(event => event.seq <= disk.at(-1)!.seq)).toHaveLength(disk.length)
  return wire.slice(0, disk.length).map(event => event.seq)
}

async function checkView(page: Page, disk: readonly SessionEvent[]) {
  const calls = disk.filter(event => event.type === 'tool/result')
  for (const result of calls) {
    const rendered = result.data.message.content.flatMap(block => block.type === 'text' ? markers(block.text) : [])
    expect(rendered).toHaveLength(1)
    await expandTool(page, result.data.message.toolCallId, rendered[0]!)
  }
  await expect.poll(() => shownMarkers(page), { timeout: limit }).toEqual(diskMarkers(disk))
  const toolRows = flow(page).locator('[data-chat-call-id]:visible')
  const shownTools = await toolRows.evaluateAll(nodes => nodes.map(node => node.getAttribute('data-chat-call-id') ?? ''))
  const ends = disk.filter(event => event.type === 'turn/end')
  expect(ends).toHaveLength(1)
  const reason = ends[0]!.data.reason
  return {
    diskMarkers: diskMarkers(disk), shownMarkers: await shownMarkers(page),
    diskSeqs: disk.map(event => event.seq), diskTools: calls.map(event => event.data.message.toolCallId),
    shownTools, transientRows: await visibleLive(page).count(),
    endReason: reason.kind === 'error' ? `error:${reason.error.code}`
      : reason.kind === 'aborted' ? `aborted:${reason.reason.kind}` : reason.kind,
  }
}

it.each(cases)('$name', async scenario => {
  const plan = JSON.parse(execFileSync(process.env.DSH_RESULT_STREAM_RECOVERY_LEAN!, ['--predict'], {
    input: JSON.stringify({id: 1, input: scenario}) + '\n', encoding: 'utf8',
  })).output
  const otherMarkers = JSON.parse(execFileSync(process.env.DSH_RESULT_STREAM_RECOVERY_LEAN!, ['--other'], {
    input:JSON.stringify({id:1,input:bFinal})+'\n', encoding:'utf8',
  })).output
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-result-recovery-'))
  const adapter = new ScriptedAdapter(scenario)
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let failed = false
  let stage = 'starting two isolated Web sessions'
  const live = new Map<SessionId, SessionEvent[]>()
  let toolHeld = false
  try {
    const overlay = join(fixture, 'overlay.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    const scaffold = await launchWebScaffold({ extraOverlayPath: overlay })
    host = scaffold
    scaffold.ctx.effect(() => scaffold.ctx.llm.registerAdapter([provider], adapter), 'unit20 scripted model')
    scaffold.ctx.on('session/event', (session, event) => {
      const events = live.get(session.id) ?? []
      events.push(event)
      live.set(session.id, events)
    })
    scaffold.ctx.on('tools/execute', async (exec, next) => {
      if (exec.callId === call('a', 2).id) {
        toolHeld = true
        await adapter.allowMiddle.promise
      }
      return next()
    }, { prepend: true })
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_RESULT_STREAM_RECOVERY_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    const transport = await watchFollow(page)
    await page.goto(scaffold.authenticatedUrl)
    await connectFreshWorkspace(page, scaffold.workspaceCwd)
    const bSettled = scaffold.whenTurnSettled(65_000)
    void bSettled.catch(() => {})
    const b = await submit(page, bPrompt)
    expect(await bSettled).toBe(b)
    await flow(page).getByText(bFinal, { exact: true }).waitFor({ timeout: limit })
    const bDiskBefore = await readPersistedEvents(scaffold, b)
    expect((await checkView(page, bDiskBefore)).shownMarkers).toEqual(otherMarkers)
    await page.getByRole('button', { name: 'New session', exact: true }).last().click()
    await flow(page).getByText(bFinal, { exact: true }).waitFor({ state: 'detached', timeout: limit })
    const aSettled = scaffold.whenTurnSettled(65_000)
    void aSettled.catch(() => {})
    const a = await submit(page, aPrompt)
    expect(a).not.toBe(b)

    async function select(id: SessionId) {
      await revealNavigationDrawer(page, 'en')
      const row = page.locator(`[data-row-key="session:${id}"]`)
      await row.click({ timeout: limit })
      await expect.poll(() => row.getAttribute('aria-selected'), { timeout: limit }).toBe('true')
    }
    function current(id: SessionId) {
      return transport.follows.findLast(follow => follow.sessionId === id && follow.frames.some(frame => frame.type === 'snapshot'))
    }
    async function flush(id: SessionId) {
      const agent = scaffold.ctx.agents.get(id)
      if (!agent) throw new Error('The fixture session has no published Agent')
      await scaffold.ctx.sessions.flush(agent.session)
      return readPersistedEvents(scaffold, id)
    }
    const afterCut = scenario.transition !== 'switchSession'
    let navigations = 0
    page.on('framenavigated', frame => { if (frame === page.mainFrame()) navigations++ })
    stage = 'locating the actual reply or tool-result boundary'
    if (scenario.lane === 'reply') {
      await visibleLive(page).getByText(head, { exact: true }).waitFor({ timeout: limit })
    } else {
      await expect.poll(() => toolHeld, { timeout: limit }).toBe(true)
      expect(live.get(a)?.some(event => event.type === 'tool/result' && event.data.message.toolCallId === call('a', 2).id))
        .toBe(false)
    }
    await expect.poll(() => current(a), { timeout: limit }).toBeDefined()
    const original = current(a)!
    let recoveredFollow: Follow | undefined
    let targetHeld = false
    let stayedInOtherSession = true

    const hasTarget = (value: SessionFollowFrame) => scenario.lane === 'reply'
      ? value.type === 'assistant-stream' && value.frame.type === 'chunk' && JSON.stringify(value.frame.chunk).includes(middle)
      : isResult(value, call('a', 2).id)

    const stages = JSON.parse(execFileSync(process.env.DSH_RESULT_STREAM_RECOVERY_LEAN!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:scenario})+'\n',
    })).output
    async function checkpoint() {
      const target = scenario.lane === 'reply' ? middle : 'U20_A_RESULT_2'
      const screen = (await shownMarkers(page)).filter(token => token === target).length
      const stored = diskMarkers(await flush(a)).filter(token => token === target).length
      expect([screen,stored]).toEqual(stages.shift())
    }
    await checkpoint()
    if (afterCut) {
      transport.dropNextBy((follow, value) => follow.sessionId === a && hasTarget(value))
      adapter.allowMiddle.resolve()
      await expect.poll(() => transport.held?.follow.sessionId, { timeout: limit }).toBe(a)
      expect(transport.held?.follow).toBe(original)
      expect(original.frames.some(hasTarget)).toBe(false)
      expect(await flow(page).getByText(new RegExp(scenario.lane === 'reply' ? middle : 'U20_A_RESULT_2', 'u'))
        .filter({ visible: true }).count()).toBe(0)
      targetHeld = hasTarget(transport.held!.value)
      if (scenario.lane === 'tool') {
        expect(diskMarkers(await flush(a))).toContain('U20_A_RESULT_2')
      }
      await checkpoint()
      stage = 'receiving the fresh follow snapshot'
      if (scenario.transition === 'reconnect') await transport.disconnect(original)
      else await page.reload()
      await expect.poll(() => current(a)?.socket !== original.socket && current(a) !== undefined, { timeout: limit }).toBe(true)
      recoveredFollow = current(a)
      const snapshot = recoveredFollow?.frames.find(frame => frame.type === 'snapshot')
      if (!snapshot) throw new Error('The recovery opened without an A snapshot')
      expect(snapshot.header.id).toBe(a)
      const missed = transport.held?.value
      if (scenario.lane === 'reply') {
        const active = snapshot.assistantStream?.activeAttempt
        if (active === undefined || missed?.type !== 'assistant-stream' || missed.frame.type !== 'chunk') {
          throw new Error('The recovery did not contain the dropped attempt')
        }
        expect(active.attemptId).toBe(missed.frame.attemptId)
        expect(active.nextIndex).toBeGreaterThan(missed.frame.index)
        expect(JSON.stringify(active?.stream)).toContain(middle)
        await visibleLive(page).getByText(`${head} ${middle}`, { exact: true }).waitFor({ timeout: limit })
      } else {
        if (missed?.type !== 'event') throw new Error('The missed tool result was not a durable event')
        expect(snapshot.records).toContainEqual(missed)
        expect(snapshot.cursor).toBeGreaterThanOrEqual(missed.event.seq)
        await expandTool(page, call('a', 2).id, 'U20_A_RESULT_2')
      }
      await checkpoint()
    } else {
      stage = 'continuing A while the browser shows B'
      targetHeld = !live.get(a)?.some(event =>
        scenario.lane === 'reply' ? event.type === 'assistant/message'
          && event.data.message.content.some(block => block.type === 'text' && block.text.includes(head))
          : event.type === 'tool/result' && event.data.message.toolCallId === call('a', 2).id,
      )
      await select(b)
      await flow(page).getByText(bFinal, { exact: true }).waitFor({ timeout: limit })
      expect((await checkView(page, bDiskBefore)).shownMarkers).toEqual(otherMarkers)
      await checkpoint()
      adapter.allowMiddle.resolve()
    }
    if (scenario.ending === 'cancel') {
      stage = 'cancelling the restored live response'
      const acknowledgement = page.waitForResponse('**/api/session/cancel', { timeout: limit })
      await page.getByRole('button', { name: 'Stop generating', exact: true }).click()
      expect(await (await acknowledgement).json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
      await expect.poll(() => adapter.aSignal?.aborted, { timeout: limit }).toBe(true)
    }
    adapter.allowSettlement.resolve()
    expect(await aSettled).toBe(a)
    if (!afterCut) {
      expect((await checkView(page, bDiskBefore)).shownMarkers).toEqual(otherMarkers)
      const selected = page.locator(`[data-row-key="session:${b}"]`)
      stayedInOtherSession = await selected.getAttribute('aria-selected') === 'true'
        && (await shownMarkers(page)).every(marker => marker.startsWith('U20_B_'))
      await select(a)
    }

    stage = 'comparing each recovered view with its own durable journal'
    expect(navigations).toBe(scenario.transition === 'reload' ? 1 : 0)
    const aDisk = await flush(a)
    const bDisk = await flush(b)
    expect(bDisk).toEqual(bDiskBefore)
    expect(aDisk).toEqual(live.get(a))
    expect(bDisk).toEqual(live.get(b))
    const terminal = scenario.ending === 'complete' ? flow(page).getByText(`${head} ${middle} ${tail}`, { exact: true })
      : scenario.ending === 'fail' ? flow(page).getByRole('status').filter({ hasText: 'This turn failed' })
        : page.locator('[data-turn-process="1"]').filter({ hasText: 'Stopped' })
    await terminal.waitFor({ timeout: limit })
    await expect.poll(() => visibleLive(page).count(), { timeout: limit }).toBe(0)
    if (scenario.ending === 'fail') {
      expect(aDisk.filter(event => event.type === 'assistant/attempt')).toHaveLength(1)
    } else if (scenario.ending === 'cancel') {
      expect(aDisk.filter(event => event.type === 'assistant/message' && event.data.interrupted === true)).toHaveLength(1)
    }
    const terminalView = await terminal.isVisible()
    const aView = await checkView(page, aDisk)
    await expect.poll(() => current(a)?.frames.some(frame => frame.type === 'event' && frame.event.type === 'turn/end') ||
      current(a)?.frames.some(frame => frame.type === 'snapshot' && frame.records.some(record => record.event.type === 'turn/end')),
    { timeout: limit }).toBe(true)
    expect({markers: aView.shownMarkers, tools: aView.shownTools, end: aView.endReason}).toEqual(plan)
    const aJournal = expectJournal(current(a)!, aDisk)

    await select(b)
    await flow(page).getByText(bFinal, { exact: true }).waitFor({ timeout: limit })
    const bView = await checkView(page, bDisk)
    expect([bView.shownMarkers,bView.diskMarkers]).toEqual([otherMarkers,otherMarkers])
    const bJournal = expectJournal(current(b)!, bDisk)
    const workspace = join(scaffold.workspaceCwd, 'workspace')
    expect((await readFile(join(workspace, effects), 'utf8')).trimEnd().split('\n'))
      .toEqual(scenario.lane === 'reply' ? ['b1', 'a1'] : ['b1', 'a1', 'a2'])
    expect(adapter.attempts).toEqual({ a: 2, b: 2 })
    expect(consoleWatch.pageErrors).toEqual([])

    const binary = process.env.DSH_RESULT_STREAM_RECOVERY_LEAN
    if (!binary) throw new Error('Run this suite through evidence/recovery/unit20-result-stream-recovery/run.sh')
    const output = {
      a: { ...aView, wireSeqs: aJournal }, b: { ...bView, wireSeqs: bJournal },
      targetHeld, recoveryAtRightBoundary: afterCut ? recoveredFollow !== undefined : a !== b,
      stayedInOtherSession, terminalView,
    }
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    adapter.allowMiddle.resolve()
    adapter.allowSettlement.resolve()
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
}, 110_000)
