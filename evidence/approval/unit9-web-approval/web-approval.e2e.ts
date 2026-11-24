/**
 * Exercise the stock Web composition, its native executor and approval UI.
 * The model responses are scripted; every user decision comes from a real
 * browser button. Only the parallel fixture substitutes a tool body.
 */
import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type WebSocketRoute } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { StreamChunk, ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { defineTool } from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-user-approval'
import { launchWebScaffold, type WebScaffold, watchConsole } from './scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from './support.ts'

type Slot = 'a' | 'b'
type Reconnect = 'none' | 'afterDisplay' | 'beforeDisplay'
type Case = { name: string; parallel: boolean; reconnect: Reconnect; secondAllowed: boolean }

const cases: Case[] = [
  { name: 'two native Bash escalations from one assistant message', parallel: false, reconnect: 'none', secondAllowed: true },
  { name: 'native Bash approval survives WebSocket loss after display', parallel: false, reconnect: 'afterDisplay', secondAllowed: true },
  { name: 'native Bash approval intercepted before display returns on reconnect', parallel: false, reconnect: 'beforeDisplay', secondAllowed: true },
  { name: 'two simultaneous approvals, both granted in the composer', parallel: true, reconnect: 'none', secondAllowed: true },
  { name: 'two simultaneous approvals, with one rejected', parallel: true, reconnect: 'none', secondAllowed: false },
  { name: 'two simultaneous approvals survive WebSocket loss after display', parallel: true, reconnect: 'afterDisplay', secondAllowed: true },
  { name: 'an approval arriving on a lost socket is shown after reconnect', parallel: true, reconnect: 'beforeDisplay', secondAllowed: true },
]
const slots = ['a', 'b'] as const
const ids = { a: 'web-approval-proof-a', b: 'web-approval-proof-b' }
const reason = { a: 'Approve marker WEB_APPROVAL_A', b: 'Approve marker WEB_APPROVAL_B' }
const markerFile = { a: 'approval-result-a.txt', b: 'approval-result-b.txt' }
const done = 'WEB_APPROVAL_TURN_COMPLETE'
const limit = 12_000

function script(parallel: boolean) {
  const chunks: StreamChunk[] = slots.flatMap((slot, index): StreamChunk[] => {
    const id = brandString<ToolCallId>(ids[slot])
    const name = parallel ? 'approval_probe' : 'bash'
    const args = JSON.stringify(parallel ? { slot } : {
      command: `printf %s ${slot} > ${markerFile[slot]}`,
      description: `Write marker ${slot}`, sandbox_permissions: 'workspace-write', justification: reason[slot],
    })
    return [
      { type: 'block-start', index, blockType: 'tool-call' },
      { type: 'tool-call-delta', index, id, name, argumentsDelta: args },
      { type: 'block-end', index, block: { type: 'tool-call', id, name, arguments: args } },
    ]
  })
  return [
    { kind: 'chunks', chunks: [
      ...chunks, { type: 'usage', usage: { inputTokens: 10, outputTokens: 5 } },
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

function registerParallelTool(scaffold: WebScaffold, workspace: string) {
  scaffold.ctx.tools.register(defineTool({
    name: 'approval_probe',
    description: 'Request approval to record one harmless marker in the test workspace.',
    parameters: { slot: { type: 'string', enum: ['a', 'b'], required: true } },
    isConcurrencySafe: () => true,
    output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
    async execute(args, exec) {
      const slot = args.slot
      if ((slot !== 'a' && slot !== 'b') || exec.agent === undefined) throw new Error('Invalid fixture call')
      const decision = await scaffold.ctx.approval.request({
        agent: exec.agent, callId: exec.callId, toolName: exec.name,
        reason: reason[slot], signal: exec.signal,
      })
      if (decision !== 'allowed-once') throw new Error(`Approval fixture: ${decision}`)
      await writeFile(join(workspace, markerFile[slot]), slot, { flag: 'wx' })
      return slot
    },
  }))
}

function observeTransport(page: Page, reconnect: Reconnect) {
  const sockets: { client: WebSocketRoute; server: WebSocketRoute; retired: boolean }[] = []
  let ready = 0
  let lostApproval = false
  const approvalFrames: { generation: number; eventId: string; callId: string }[] = []

  async function cut(socket: typeof sockets[number]) {
    socket.retired = true
    await Promise.all([
      socket.client.close({ code: 1012, reason: 'test carrier loss' }),
      socket.server.close({ code: 1012, reason: 'test carrier loss' }),
    ])
  }

  return {
    async route() {
      await page.routeWebSocket('**/api/remote.mux', client => {
        const server = client.connectToServer()
        const socket = { client, server, retired: false }
        sockets.push(socket)
        const generation = sockets.length
        server.onMessage(async message => {
          if (socket.retired) return
          const frame = JSON.parse(String(message)) as {
            type?: string
            value?: { type?: string; event?: string; eventId?: string; request?: { callId?: string } }
          }
          const event = frame.value
          if (frame.type === 'item' && event?.type === 'ready') ready++
          if (frame.type === 'item' && event?.type === 'waterfall' && event.event === 'approval/request') {
            approvalFrames.push({ generation, eventId: event.eventId ?? '', callId: event.request?.callId ?? '' })
            if (reconnect === 'beforeDisplay' && !lostApproval) {
              lostApproval = true
              await cut(socket)
              return
            }
          }
          client.send(message)
        })
      })
    },
    async ready() { await expect.poll(() => ready, { timeout: limit }).toBeGreaterThan(0) },
    async reconnect() {
      const previous = ready
      const active = sockets.at(-1)
      if (active === undefined) throw new Error('No WebSocket to disconnect')
      await cut(active)
      await expect.poll(() => ready, { timeout: limit }).toBeGreaterThan(previous)
    },
    async waitForDroppedApproval() {
      await expect.poll(() => lostApproval && ready >= 2, { timeout: limit }).toBe(true)
    },
    approvalFrames,
  }
}

function checkWithLean(input: unknown, output: unknown) {
  const binary = process.env.DSH_WEB_APPROVAL_LEAN
  if (binary === undefined) throw new Error('Run this suite through evidence/approval/unit9-web-approval/run.sh')
  const verdict = execFileSync(binary, {
    input: JSON.stringify({ id: 1, input, output }) + '\n', encoding: 'utf8', timeout: 3_000,
  })
  expect(JSON.parse(verdict)).toMatchObject({ verdict: 'accept' })
}

it.each(cases)('$name', async (scenario) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-web-approval-proof-'))
  let scaffold: WebScaffold | undefined
  let browser: Browser | undefined
  const audit: SessionEvent[] = []
  try {
    const replayOverride = join(fixture, 'replay.override.json')
    await writeFile(replayOverride, JSON.stringify(script(scenario.parallel)))
    const host = await launchWebScaffold({
      replayFixture: join(fixture, 'override-only.jsonl'), replayOverride, compareReplaySession: false,
    })
    scaffold = host
    const workspace = join(host.workspaceCwd, 'workspace')
    if (scenario.parallel) registerParallelTool(host, workspace)
    host.ctx.on('session/event', (_session, event) => {
      if (event.type === 'approval/asked' || event.type === 'approval/decided' || event.type === 'turn/end') audit.push(event)
    })

    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_WEB_APPROVAL_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    const transport = observeTransport(page, scenario.reconnect)
    await transport.route()
    await page.goto(host.authenticatedUrl, { waitUntil: 'load' })
    await transport.ready()
    await connectFreshWorkspace(page, host.workspaceCwd)
    let pageNavigations = 0
    page.on('framenavigated', frame => { if (frame === page.mainFrame()) pageNavigations++ })
    if (!scenario.parallel) {
      await page.locator('[aria-label^="Access mode"]').click()
      await page.getByRole('menuitem', { name: 'Read Only' }).click()
      await expect.poll(() => page.locator('[aria-label="Access mode, current: Read Only"]').count(), { timeout: limit }).toBe(1)
    }

    const panel = page.locator('[data-approval-key]:visible')
    const allow = panel.getByRole('button', { name: 'Allow once', exact: true })
    const reject = panel.getByRole('button', { name: /^(Deny|Reject)$/ })
    async function visible(): Promise<Slot[]> {
      const current: Slot[] = []
      for (const card of await panel.all()) {
        const text = await card.innerText()
        const labels = slots.filter(slot => text.includes(reason[slot]))
        if (labels.length !== 1) throw new Error(`Unrecognized approval card: ${text}`)
        const decision = card.getByRole('button', { name: 'Allow once', exact: true })
        if (await decision.isEnabled()) current.push(labels[0]!)
      }
      return current
    }

    function asked(slot: Slot) {
      return audit.filter((event): event is SessionEvent<'approval/asked'> =>
        event.type === 'approval/asked' && event.data.callId === ids[slot])
    }
    async function state(slot: Slot) {
      const requests = asked(slot)
      const approvalIds = new Set(requests.map(event => event.data.id))
      const decisions = audit.flatMap(event =>
        event.type === 'approval/decided' && approvalIds.has(event.data.id) ? [event.data.outcome] : [])
      const path = join(workspace, markerFile[slot])
      let ran = false
      try {
        expect(await readFile(path, 'utf8')).toBe(slot)
        ran = true
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code !== 'ENOENT') throw error
      }
      return { asks: requests.length, decisions, ran }
    }
    const snapshot = async () => ({ a: await state('a'), b: await state('b'), visible: await visible() })

    const settled = host.whenTurnSettled(50_000)
    void settled.catch(() => {})
    const composer = page.locator('[data-composer-input]').first()
    await composer.fill('Run the scripted approval scenario.')
    await composer.press('Enter')

    if (scenario.parallel) {
      // The first button may appear early; these are two concurrent Host
      // requests only if both asks are logged before any response is sent.
      await expect.poll(() => asked('a').length + asked('b').length, { timeout: limit }).toBe(2)
    }
    if (scenario.reconnect === 'beforeDisplay') await transport.waitForDroppedApproval()
    if (scenario.reconnect === 'afterDisplay') {
      await allow.waitFor({ timeout: limit })
      await expect.poll(() => transport.approvalFrames.length, { timeout: limit })
        .toBe(scenario.parallel ? 2 : 1)
      await transport.reconnect()
    }

    await allow.waitFor({ timeout: limit })
    const frameCount = scenario.parallel ? 2 : 1
    const arrivals = () => transport.approvalFrames.filter(frame => frame.generation === transport.approvalFrames.at(-1)?.generation)
    await expect.poll(() => arrivals().length, {timeout: limit}).toBe(frameCount)
    const delivered = arrivals().map(frame => slots.find(slot => ids[slot] === frame.callId))
    expect(new Set(delivered).size).toBe(frameCount)
    const plan = JSON.parse(execFileSync(process.env.DSH_WEB_APPROVAL_LEAN!, ['--composer'], {
      input: JSON.stringify({id: 1, input: {delivered, parallel:scenario.parallel, secondAllowed:scenario.secondAllowed}}) + '\n', encoding: 'utf8',
    })).output
    await expect.poll(visible, {timeout: limit}).toEqual(plan[0].visible)
    const first = await snapshot()
    expect(first).toEqual(plan[0])
    expect(first.visible).toHaveLength(1)
    const selected = first.visible[0]!
    await panel.filter({ hasText: reason[selected] }).getByRole('button', { name: 'Allow once', exact: true }).click()
    await expect.poll(async () => (await state(selected)).ran, { timeout: limit }).toBe(true)

    const remaining = selected === 'a' ? 'b' : 'a'
    await panel.filter({ hasText: reason[remaining] }).getByRole('button', { name: 'Allow once', exact: true })
      .waitFor({ timeout: limit })
    const second = await snapshot()
    expect(second).toEqual(plan[1])
    if (scenario.secondAllowed) await allow.click()
    else await reject.click()

    await settled
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    await expect.poll(() => panel.count(), { timeout: limit }).toBe(0)
    const final = await snapshot()
    expect(final).toEqual(plan[2])
    checkWithLean(
      { parallel: scenario.parallel, reconnects: scenario.reconnect !== 'none', first: selected, secondAllowed: scenario.secondAllowed },
      { first, second, final },
    )
    expect(audit.filter(event => event.type === 'approval/decided')).toHaveLength(2)
    expect(consoleWatch.pageErrors).toEqual([])
    expect(pageNavigations).toBe(0)
    if (scenario.reconnect !== 'none') {
      const firstDeliveries = transport.approvalFrames.filter(frame => frame.generation === 1)
      const replayed = transport.approvalFrames.filter(frame => frame.generation > 1)
      expect(firstDeliveries.length).toBeGreaterThan(0)
      expect(firstDeliveries.every(old => old.eventId.length > 0
        && replayed.some(fresh => fresh.eventId === old.eventId && fresh.callId === old.callId))).toBe(true)
    }
  } catch (error) {
    const relevant = audit.map(event => ({ type: event.type, data: event.data }))
    throw new Error(`${scenario.name}: ${String(error)}\nApproval audit: ${JSON.stringify(relevant)}`, { cause: error })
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
}, 80_000)
