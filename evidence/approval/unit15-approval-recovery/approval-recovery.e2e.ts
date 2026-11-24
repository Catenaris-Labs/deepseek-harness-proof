import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type Request, type Route } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { StreamChunk, ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type {} from '@deepseek-ai/dsh-user-approval'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage, revealNavigationDrawer } from './support.ts'

const slots = ['first', 'second'] as const
type Slot = typeof slots[number]
type Choice = 'allow' | 'deny'
const callIds = { first: 'unit15-first-call', second: 'unit15-second-call' }
const reasons = { first: 'Approve unit15 first marker', second: 'Approve unit15 second marker' }
const filenames = { first: 'unit15-first.txt', second: 'unit15-second.txt' }
const prompt = 'Run the two unit15 approval checks.'
const done = 'UNIT15_APPROVAL_TURN_COMPLETE'
const limit = 15_000

const cases = [
  { name: 'pending approval survives a full reload of the only window', scenario: 'refresh' },
  { name: 'two windows answer the same approval: Allow reaches the Host first', scenario: 'allowFirst' },
  { name: 'two windows answer the same approval: Deny reaches the Host first', scenario: 'denyFirst' },
  { name: 'the approval commits but its HTTP receipt is lost and the answer is retried', scenario: 'lostReceipt' },
] as const

function script() {
  const calls = slots.flatMap((slot, index): StreamChunk[] => {
    const id = brandString<ToolCallId>(callIds[slot])
    const args = JSON.stringify({
      command: `printf '%s\\n' ${slot} >> ${filenames[slot]}`,
      description: `Record the ${slot} approval in a temporary workspace`,
      sandbox_permissions: 'workspace-write',
      justification: reasons[slot],
    })
    return [
      { type: 'block-start', index, blockType: 'tool-call' },
      { type: 'tool-call-delta', index, id, name: 'bash', argumentsDelta: args },
      { type: 'block-end', index, block: { type: 'tool-call', id, name: 'bash', arguments: args } },
    ]
  })
  return [
    { kind: 'chunks', chunks: [
      ...calls, { type: 'usage', usage: { inputTokens: 14, outputTokens: 7 } },
      { type: 'finish', reason: { kind: 'tool-calls' } },
    ] },
    { kind: 'chunks', chunks: [
      { type: 'block-start', index: 0, blockType: 'text' },
      { type: 'text-delta', index: 0, text: done },
      { type: 'block-end', index: 0, block: { type: 'text', text: done } },
      { type: 'usage', usage: { inputTokens: 20, outputTokens: 5 } },
      { type: 'finish', reason: { kind: 'stop' } },
    ] },
  ]
}

type Delivery = { clientId: string; eventId: string; agentId: string; callId: string }

async function monitor(page: Page) {
  const generations: string[] = []
  const delivered: Delivery[] = []
  await page.routeWebSocket('**/api/remote.mux', client => {
    const server = client.connectToServer()
    let clientId: string | undefined
    server.onMessage(raw => {
      const frame = JSON.parse(String(raw)) as {
        type?: string
        value?: { type: string; clientId?: string; event?: string; eventId?: string; agentId?: string; request?: { callId?: string } }
      }
      const event = frame.type === 'item' ? frame.value : undefined
      if (event?.type === 'ready' && event.clientId) {
        clientId = event.clientId
        generations.push(clientId)
      }
      if (clientId && event?.type === 'waterfall' && event.event === 'approval/request'
          && event.eventId && event.agentId && event.request?.callId) {
        delivered.push({ clientId, eventId: event.eventId, agentId: event.agentId, callId: event.request.callId })
      }
      client.send(raw)
    })
  })
  function current(slot: Slot): Delivery | undefined {
    return delivered.findLast(item => item.clientId === generations.at(-1) && item.callId === callIds[slot])
  }
  return { generations, current }
}

const matchesReply = (url: URL) => /\/api\/(?:\$|%24)events\/result$/iu.test(url.pathname)

function button(page: Page, slot: Slot, choice: Choice) {
  const panel = page.locator('[data-approval-key]:visible', { hasText: reasons[slot] })
  return panel.getByRole('button', { name: choice === 'allow' ? 'Allow once' : /^(Deny|Reject)$/, exact: true })
}

async function shown(page: Page, slot: Slot, transport: Awaited<ReturnType<typeof monitor>>) {
  await button(page, slot, 'allow').waitFor({ timeout: limit })
  await expect.poll(() => transport.current(slot), { timeout: limit }).toBeDefined()
  const delivery = transport.current(slot)
  if (!delivery) throw new Error('The visible browser approval has no matching Host delivery')
  return delivery
}

type Held = { route: Route; request: Request }

async function holdAnswer(page: Page, delivery: Delivery, choice: Choice, pending: Set<Route>) {
  let held: Held | undefined
  await page.route(matchesReply, async route => {
    const request = route.request()
    const body = request.postDataJSON() as { payload: { args: { eventId: string; clientId: string; outcome: { kind: string; value?: string } } } }
    const args = body.payload.args
    if (args.eventId !== delivery.eventId || args.outcome.kind !== 'result') {
      await route.continue()
      return
    }
    pending.add(route)
    held = { route, request }
  })
  return async () => {
    await expect.poll(() => held, { timeout: limit }).toBeDefined()
    if (!held) throw new Error('No browser result HTTP request was captured')
    expect(held.request.postDataJSON()).toMatchObject({ payload: { args: {
      clientId: delivery.clientId, eventId: delivery.eventId,
      outcome: { kind: 'result', value: choice === 'allow' ? 'allowed-once' : 'rejected' },
    } } })
    return held
  }
}

async function markerCount(workspace: string, slot: Slot): Promise<number> {
  try {
    const lines = (await readFile(join(workspace, filenames[slot]), 'utf8')).trimEnd().split('\n')
    expect(lines.every(line => line === slot)).toBe(true)
    return lines.length
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return 0
    throw error
  }
}

function assertSameApproval(observed: Delivery, original: Delivery) {
  expect(observed).toMatchObject({ callId: original.callId, eventId: original.eventId, agentId: original.agentId })
  expect(observed.clientId).not.toBe(original.clientId)
}

it.each(cases)('$name', async ({ scenario }) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-approval-recovery-'))
  const pending = new Set<Route>()
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  let failed = false
  let stage = 'opening the first window'
  try {
    const replayOverride = join(fixture, 'replay.override.json')
    await writeFile(replayOverride, JSON.stringify(script()))
    const host = await launchWebScaffold({
      replayFixture: join(fixture, 'override-only.jsonl'), replayOverride, compareReplaySession: false,
    })
    scaffold = host
    const binary = process.env.DSH_APPROVAL_RECOVERY_LEAN
    if (!binary) throw new Error('Run this suite through evidence/approval/unit15-approval-recovery/run.sh')
    const frames = JSON.parse(execFileSync(binary, ['--windows'], {
      input: JSON.stringify({id: 1, input: scenario}) + '\n', encoding: 'utf8',
    })).output
    const workspace = join(host.workspaceCwd, 'workspace')
    const audit: SessionEvent[] = []
    host.ctx.on('session/event', (_session, event) => {
      if (event.type === 'approval/asked' || event.type === 'approval/decided') audit.push(event)
    })
    function asked(slot: Slot) {
      return audit.filter((event): event is SessionEvent<'approval/asked'> =>
        event.type === 'approval/asked' && event.data.callId === callIds[slot])
    }
    function decisions(slot: Slot): Choice[] {
      const ids = new Set(asked(slot).map(event => event.data.id))
      return audit.flatMap(event => {
        if (event.type !== 'approval/decided' || !ids.has(event.data.id)) return []
        if (event.data.outcome === 'allowed-once') return ['allow']
        if (event.data.outcome === 'rejected') return ['deny']
        throw new Error(`Unexpected approval outcome for ${slot}: ${event.data.outcome}`)
      })
    }
    async function snapshot() {
      return {
        firstAudit: decisions('first'), secondAudit: decisions('second'),
        firstWrites: await markerCount(workspace, 'first'), secondWrites: await markerCount(workspace, 'second'),
      }
    }

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_APPROVAL_RECOVERY_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const left = await newEnglishPage(browser)
    const leftConsole = watchConsole(left)
    const leftTransport = await monitor(left)
    await left.goto(host.authenticatedUrl)
    await connectFreshWorkspace(left, host.workspaceCwd)
    await left.locator('[aria-label^="Access mode"]').click()
    await left.getByRole('menuitem', { name: 'Read Only' }).click()
    await left.getByRole('button', { name: 'Access mode, current: Read Only' }).waitFor({ timeout: limit })
    const composer = left.locator('[data-composer-input]').first()
    const settled = host.whenTurnSettled(80_000)
    void settled.catch(() => {})
    await composer.fill(prompt)
    await composer.press('Enter')
    const original = await shown(left, 'first', leftTransport)
    expect(asked('first')).toHaveLength(1)
    expect(asked('second')).toHaveLength(0)

    expect(await snapshot()).toEqual(frames[0])
    let firstDelivery = original
    let right: Page | undefined
    let rightConsole: ReturnType<typeof watchConsole> | undefined
    let rightDelivery: Delivery | undefined
    let rightTransport: Awaited<ReturnType<typeof monitor>> | undefined
    if (scenario === 'refresh') {
      stage = 'reloading with the first approval pending'
      await left.reload()
      firstDelivery = await shown(left, 'first', leftTransport)
      assertSameApproval(firstDelivery, original)
    } else if (scenario === 'allowFirst' || scenario === 'denyFirst') {
      stage = 'opening the second window in the same conversation'
      const context = await browser.newContext({
        viewport: { width: 1680, height: 1000 }, locale: 'en-US', timezoneId: 'Asia/Shanghai',
        storageState: await left.context().storageState(),
      })
      right = await context.newPage()
      rightConsole = watchConsole(right)
      rightTransport = await monitor(right)
      await right.goto(left.url())
      await revealNavigationDrawer(right, 'en')
      const row = right.locator(`[data-row-key="session:${original.agentId}"]`)
      await row.waitFor({ timeout: limit })
      if (await row.getAttribute('aria-selected') !== 'true') await row.click({ timeout: limit })
      stage = 'waiting for the first approval in the second window'
      rightDelivery = await shown(right, 'first', rightTransport)
      assertSameApproval(rightDelivery, original)
    }
    const initial = await snapshot()
    expect(initial).toEqual(frames[1])
    const pendingViews = 1 + Number(rightDelivery !== undefined)
    const winningChoice: Choice = scenario === 'denyFirst' ? 'deny' : 'allow'
    stage = 'capturing browser answers before delivery'
    const losingChoice: Choice = winningChoice === 'allow' ? 'deny' : 'allow'
    const getFirst = await holdAnswer(left, firstDelivery, winningChoice, pending)
    const getLate = right && rightDelivery ? await holdAnswer(right, rightDelivery, losingChoice, pending) : undefined
    await Promise.all([
      button(left, 'first', winningChoice).click(),
      ...(right ? [button(right, 'first', losingChoice).click()] : []),
    ])
    const firstAnswer = await getFirst()
    const lateAnswer = await getLate?.()
    const heldAnswers = pending.size
    stage = 'delivering the winning answer'
    // Both real clicks have produced requests. Neither response has reached the Host yet.
    expect(await snapshot()).toEqual(frames[2])
    const reply = await firstAnswer.route.fetch()
    expect(await reply.json()).toMatchObject({ result: { ok: true } })
    let lostReceipt = false
    if (scenario === 'lostReceipt') {
      const failure = left.waitForEvent('requestfailed', { predicate: request => request === firstAnswer.request, timeout: limit })
      await firstAnswer.route.abort('failed')
      expect((await failure).failure()?.errorText).toMatch(/ERR_FAILED/u)
      lostReceipt = true
      await expect.poll(() => leftTransport.generations.length, { timeout: limit }).toBeGreaterThan(1)
      await expect.poll(() => leftTransport.generations.at(-1), { timeout: limit }).not.toBe(firstDelivery.clientId)
    } else {
      await firstAnswer.route.fulfill({ response: reply })
    }
    pending.delete(firstAnswer.route)

    stage = 'waiting for the next approval after the winning answer'
    const second = await shown(left, 'second', leftTransport)
    expect(second.eventId).not.toBe(original.eventId)
    expect(second.agentId).toBe(original.agentId)
    expect(asked('second')).toHaveLength(1)
    expect(asked('second')[0]?.data.id).not.toBe(asked('first')[0]?.data.id)
    const afterFirst = await snapshot()
    expect(afterFirst).toEqual(frames[3])
    stage = 'checking the late answer against the next approval'
    let secondDelivery = second
    let lateReceipt: 'noOp' | 'retired' | null = null
    if (lateAnswer && right && rightTransport) {
      assertSameApproval(await shown(right, 'second', rightTransport), second)
      // The window's transport may already have cancelled its pending fetch.
      // Forward the exact captured request through the same browser context.
      const lateReply = await right.request.fetch(lateAnswer.request)
      expect(await lateReply.json()).toMatchObject({ result: { ok: true } })
      lateReceipt = 'noOp'
      await lateAnswer.route.abort('failed').catch(() => {})
      pending.delete(lateAnswer.route)
    }
    if (lostReceipt) {
      const retryReply = await left.request.fetch(firstAnswer.request)
      expect(await retryReply.json()).toMatchObject({ result: { ok: false, error: {
        code: 'gateway/internal', message: 'typert gateway: Remote event result identifies no active event stream',
      } } })
      lateReceipt = 'retired'
      await left.reload()
      secondDelivery = await shown(left, 'second', leftTransport)
      assertSameApproval(secondDelivery, second)
      expect(leftTransport.current('first')).toBeUndefined()
    }
    await expect.poll(() => button(left, 'first', 'allow').count(), { timeout: limit }).toBe(0)
    if (right) await expect.poll(() => button(right, 'first', 'allow').count(), { timeout: limit }).toBe(0)
    const staleReplayAbsent = (await button(left, 'first', 'allow').count()) === 0 &&
      (right === undefined || (await button(right, 'first', 'allow').count()) === 0) &&
      (!lostReceipt || leftTransport.current('first') === undefined)
    const afterLate = await snapshot()
    expect(afterLate).toEqual(frames[4])

    stage = 'approving the next call and confirming durable results'
    const secondReply = left.waitForResponse(response => {
      if (!matchesReply(new URL(response.url()))) return false
      const body = response.request().postDataJSON() as { payload: { args: { eventId: string } } }
      return body.payload.args.eventId === second.eventId
    }, { timeout: limit })
    await button(left, 'second', 'allow').click()
    expect(await (await secondReply).json()).toMatchObject({ result: { ok: true } })
    const sessionId = await settled
    expect(sessionId).toBe(original.agentId)
    await left.getByText(done, { exact: true }).waitFor({ timeout: limit })
    if (right) await right.getByText(done, { exact: true }).waitFor({ timeout: limit })
    await expect.poll(() => left.locator('[data-approval-key]:visible').count(), { timeout: limit }).toBe(0)
    if (right) await expect.poll(() => right.locator('[data-approval-key]:visible').count(), { timeout: limit }).toBe(0)
    const final = await snapshot()
    expect(final).toEqual(frames[5])
    const persisted = await readPersistedEvents(host, sessionId)
    expect(persisted.filter(event => event.type === 'approval/asked' || event.type === 'approval/decided')).toEqual(audit)
    expect(audit.map(event => event.type)).toEqual(['approval/asked', 'approval/decided', 'approval/asked', 'approval/decided'])
    expect(persisted.filter(event => event.type === 'tool/result')
      .map(event => event.data.message.toolCallId)).toEqual(Object.values(callIds))
    expect(persisted.filter(event => event.type === 'turn/end').map(event => event.data.reason.kind)).toEqual(['completed'])
    expect(leftConsole.pageErrors).toEqual([])
    if (rightConsole) expect(rightConsole.pageErrors).toEqual([])

    const output = { initial, pendingViews, heldAnswers, afterFirst, afterLate, final, lostReceipt, lateReceipt, staleReplayAbsent }
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
    })
    expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    await Promise.allSettled([...pending].map(route => route.abort('failed')))
    try {
      await browser?.close()
    } finally {
      try {
        await scaffold?.close().catch(error => { if (!failed) throw error })
      } finally {
        await rm(fixture, { recursive: true, force: true })
      }
    }
  }
}, 100_000)
