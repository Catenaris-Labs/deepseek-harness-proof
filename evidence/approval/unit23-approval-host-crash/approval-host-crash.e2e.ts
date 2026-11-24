import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type Route } from 'playwright'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type { WorkspaceCreateValue } from '@deepseek-ai/dsh-api-workspace-controller/types'
import type {} from '@deepseek-ai/dsh-user-approval'
import { expandTurnProcesses, newEnglishPage, revealNavigationDrawer } from '../support.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

const wait = 20_000
const done = 'U23_FRESH_DONE'
const slots = {
  prior: { callId: 'u23-prior-call', reason: 'Unit 23 previously settled approval', file: 'prior-effect.txt' },
  old: { prompt: 'U23_OLD_PROMPT', callId: 'u23-old-call', reason: 'Unit 23 old approval', file: 'old-effect.txt' },
  fresh: { prompt: 'U23_FRESH_PROMPT', callId: 'u23-fresh-call', reason: 'Unit 23 fresh approval', file: 'fresh-effect.txt' },
}
type Slot = keyof typeof slots
type PromptSlot = Exclude<Slot, 'prior'>
const cases = [
  { name: 'rejects a captured old-window approval immediately after restart', scenario: 'noNewRequest' },
  { name: 'rejects an old-window approval while a fresh request is open', scenario: 'newRequestPending' },
] as const

function sse(...events: object[]) {
  return events.map(event => `data: ${JSON.stringify(event)}\n\n`).join('')
}

function reply(slot: Slot | undefined, workspace: string) {
  const call = slot === undefined ? undefined : slots[slot]
  const block = call === undefined ? { type: 'text', text: done }
    : { type: 'tool_use', id: call.callId, name: 'bash', input: {} }
  const args = call === undefined ? undefined : {
    command: `printf '%s\\n' ${slot} >> ${call.file}`,
    workdir: workspace,
    description: `Write test-only marker for ${slot}`,
    sandbox_permissions: 'danger-full-access',
    justification: call.reason,
  }
  return sse(
    { type: 'message_start', message: { id: 'unit23-provider', usage: { input_tokens: 20, output_tokens: 0 } } },
    { type: 'content_block_start', index: 0, content_block: block },
    ...(args === undefined ? [] : [{
      type: 'content_block_delta', index: 0, delta: { type: 'input_json_delta', partial_json: JSON.stringify(args) },
    }]),
    { type: 'content_block_stop', index: 0 },
    { type: 'message_delta', delta: { stop_reason: call === undefined ? 'end_turn' : 'tool_use' }, usage: { output_tokens: 5 } },
    { type: 'message_stop' },
  )
}

async function localProvider(workspace: string, withPriorDecision: boolean) {
  const requests: { generation: number; slot: PromptSlot; hasResult: boolean }[] = []
  const errors: string[] = []
  let generation = 0
  const server = createServer(async (request, response) => {
    try {
      if (request.method !== 'POST' || !request.url?.endsWith('/messages')) {
        response.writeHead(404).end()
        return
      }
      let body = ''
      for await (const part of request) body += String(part)
      const parsed = JSON.parse(body) as {
        tools?: { name: string }[]
        messages?: { role: string; content: { type: string; text?: string; tool_use_id?: string }[] }[]
      }
      let pending: Slot | undefined
      if (parsed.tools?.some(tool => tool.name === 'bash')) {
        const blocks = parsed.messages?.filter(message => message.role === 'user').flatMap(message => message.content) ?? []
        const last = blocks.findLast(block => block.type === 'text' && block.text?.startsWith('U23_'))?.text
        const slot = (['old', 'fresh'] as const).find(name => slots[name].prompt === last)
        if (slot === undefined) throw new Error('No fixture prompt in tool-bearing request')
        const hasResult = blocks.some(block => block.type === 'tool_result' && block.tool_use_id === slots[slot].callId)
        requests.push({ generation, slot, hasResult })
        if (!hasResult) {
          const priorFinished = blocks.some(block => block.type === 'tool_result' && block.tool_use_id === slots.prior.callId)
          pending = slot === 'old' && withPriorDecision && !priorFinished ? 'prior' : slot
        }
      }
      response.writeHead(200, { 'content-type': 'text/event-stream' }).end(reply(pending, workspace))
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
  if (typeof address !== 'object' || address === null) throw new Error('The local provider did not bind')
  return {
    url: `http://127.0.0.1:${address.port}`, requests, errors,
    useGeneration: (value: number) => { generation = value },
    async close() {
      const done = new Promise<void>((resolve, reject) => { server.close(error => error ? reject(error) : resolve()) })
      server.closeAllConnections()
      await done
    },
  }
}

type Delivery = { eventId: string; clientId: string; agentId: string; callId: string }
type HeldAnswer = { route: Route; url: string; body: string }
const replyEndpoint = (url: URL) => /\/api\/(?:\$|%24)events\/result$/iu.test(url.pathname)

function button(page: Page, slot: Slot) {
  return page.locator('[data-approval-key]:visible', { hasText: slots[slot].reason })
    .getByRole('button', { name: 'Allow once', exact: true })
}

async function monitor(page: Page) {
  const deliveries: Delivery[] = []
  await page.routeWebSocket('**/api/remote.mux', client => {
    const server = client.connectToServer()
    let clientId: string | undefined
    server.onMessage(raw => {
      const frame = JSON.parse(String(raw)) as {
        type?: string
        value?: { type: string; clientId?: string; event?: string; eventId?: string; agentId?: string; request?: { callId?: string } }
      }
      const event = frame.type === 'item' ? frame.value : undefined
      if (event?.type === 'ready') clientId = event.clientId
      if (clientId && event?.type === 'waterfall' && event.event === 'approval/request'
        && event.eventId && event.agentId && event.request?.callId) {
        deliveries.push({ clientId, eventId: event.eventId, agentId: event.agentId, callId: event.request.callId })
      }
      client.send(raw)
    })
  })
  return async (slot: Slot) => {
    await button(page, slot).waitFor({ timeout: wait })
    const find = () => deliveries.findLast(value => value.callId === slots[slot].callId)
    await expect.poll(find, { timeout: wait }).toBeDefined()
    return find()!
  }
}

async function holdAllow(page: Page, delivery: Delivery, pending: Set<Route>): Promise<HeldAnswer> {
  let held: HeldAnswer | undefined
  await page.route(replyEndpoint, async route => {
    const request = route.request()
    const original = request.postData()
    const data = original === null ? undefined : JSON.parse(original) as {
      payload?: { args?: { clientId?: string; eventId?: string; outcome?: { kind: string; value?: string } } }
    }
    const args = data?.payload?.args
    if (original === null || args?.eventId !== delivery.eventId || args.outcome?.kind !== 'result') {
      await route.continue()
      return
    }
    pending.add(route)
    held = { route, url: request.url(), body: original }
  })
  await button(page, 'old').click({ timeout: wait })
  await expect.poll(() => held, { timeout: wait }).toBeDefined()
  if (held === undefined) throw new Error('The original window did not produce an approval reply')
  expect(JSON.parse(held.body)).toMatchObject({ payload: { args: {
    clientId: delivery.clientId, eventId: delivery.eventId, outcome: { kind: 'result', value: 'allowed-once' },
  } } })
  return held
}

function asks(events: readonly SessionEvent[], slot: Slot) {
  return events.filter((event): event is SessionEvent<'approval/asked'> =>
    event.type === 'approval/asked' && event.data.callId === slots[slot].callId)
}

function decisions(events: readonly SessionEvent[], slot: Slot) {
  const ids = new Set(asks(events, slot).map(event => event.data.id))
  return events.flatMap(event => event.type === 'approval/decided' && ids.has(event.data.id) ? [event.data.outcome] : [])
}

function turnEnds(events: readonly SessionEvent[]) {
  return events.flatMap(event => event.type === 'turn/end' ? [event.data.reason.kind] : [])
}

async function effects(workspace: string, slot: Slot) {
  try {
    const contents = await readFile(join(workspace, slots[slot].file), 'utf8')
    const lines = contents.trimEnd().split('\n')
    expect(lines.every(line => line === slot)).toBe(true)
    return lines.length
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return 0
    throw error
  }
}

it.each(cases)('$name', async ({ scenario }) => {
  const world = await realpath(await mkdtemp(join(tmpdir(), 'dsh-unit23-approval-')))
  const workspace = join(world, 'workspace')
  const sessions = join(world, 'sessions')
  const overlay = join(world, 'approval.overlay.yml')
  const hasFresh = scenario === 'newRequestPending'
  const provider = await localProvider(workspace, hasFresh)
  const hosts: RealHost[] = []
  const heldRoutes = new Set<Route>()
  let browser: Browser | undefined
  let stage = 'preparing the isolated browser and Host'
  try {
    await mkdir(workspace)
    const fixture = process.env.DSH_UNIT23_FIXTURE
    if (fixture === undefined) throw new Error('Use evidence/approval/unit23-approval-host-crash/run.sh')
    await copyFile(fixture, join(world, 'flush-observer.mjs'))
    await writeFile(overlay, `- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(sessions)}
    compression: none
- id: session-log-deepseek
  config:
    enabled: false
- id: session-title-llm
  disabled: true
- id: workspace-controller
  config:
    documentsDirectory: ${JSON.stringify(join(world, 'Documents'))}
- insert:
    - id: unit23-flush-observer
      name: ./flush-observer.mjs
`)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_APPROVAL_HOST_CRASH_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    const engine = browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })

    async function boot(generation: number, port = 0) {
      provider.useGeneration(generation)
      const host = launchWebHost(world, provider.url, overlay, { DSH_UNIT21_CHECKPOINT: 'none' }, port)
      hosts.push(host)
      const url = await host.ready
      return { host, url, rpc: await authenticate(url) }
    }

    async function open(url: string, initial: boolean) {
      const page = await newEnglishPage(engine)
      const shown = await monitor(page)
      await page.goto(url)
      await page.waitForSelector('[class*="frame"]', { timeout: wait })
      if (initial) {
        const notice = page.getByRole('dialog', { name: 'Preview Notice' })
        await notice.getByRole('button', { name: 'Continue', exact: true }).click({ timeout: wait })
        await notice.waitFor({ state: 'detached', timeout: wait })
      }
      return { page, shown }
    }

    const first = await boot(1)
    const left = await open(first.url, true)
    const { workspace: record } = await first.rpc<WorkspaceCreateValue>('workspace/create', { path: workspace })
    expect(record.path).toBe(workspace)
    const { sessionId } = await first.rpc<{ sessionId: string }>('session/create', { workspaceId: record.workspaceId })
    const originalRequestId = randomUUID()
    type Rpc = typeof first.rpc
    async function submit(rpc: Rpc, slot: PromptSlot, requestId: string) {
      const receipt = await rpc<{ accepted: boolean }>('session/prompt', { sessionId, requestId, mode: 'queue',
        content: [{ type: 'text', text: slots[slot].prompt }],
      })
      expect(receipt.accepted).toBe(true)
    }
    async function select(page: Page) {
      await revealNavigationDrawer(page, 'en')
      const group = page.locator(`[data-row-key="workspace:${record.workspaceId}"]`)
      await group.waitFor({ timeout: wait })
      const item = page.locator(`[data-row-key="session:${sessionId}"]`)
      await expect.poll(async () => {
        if (await item.isVisible()) return true
        // Initial workspace selection can finish while the session list loads.
        if (await group.getAttribute('aria-expanded') === 'false') await group.click({ timeout: wait })
        return item.isVisible()
      }, { timeout: wait }).toBe(true)
      await item.click({ timeout: wait })
      await expect.poll(() => item.getAttribute('aria-selected'), { timeout: wait }).toBe('true')
    }
    const readDisk = () => physicalLog(sessions, sessionId)
    async function history(rpc: Rpc) {
      const response = await rpc<{ records: { type: string; event: SessionEvent }[]; hasMore: boolean }>(
        'session/events', { address: { kind: 'session', sessionId }, maxMessages: 50 },
      )
      expect(response.hasMore).toBe(false)
      return response.records.map(record => {
        expect(record.type).toBe('event')
        return record.event
      })
    }

    stage = 'waiting for the old approval and intercepting the real browser click'
    await submit(first.rpc, 'old', originalRequestId)
    await select(left.page)
    if (hasFresh) {
      await left.shown('prior')
      await button(left.page, 'prior').click({ timeout: wait })
    }
    const original = await left.shown('old')
    expect(original.agentId).toBe(sessionId)
    const held = await holdAllow(left.page, original, heldRoutes)
    await first.host.flush(sessionId)
    const ops = ['cut','restart','adopt', ...(hasFresh ? ['newAsk'] : []), 'late',
      ...(hasFresh ? ['newAllow'] : []), 'restart']
    const frames = JSON.parse(execFileSync(process.env.DSH_UNIT23_JUDGE!, ['--host'], {
      input: JSON.stringify({id:1,input:{fresh:hasFresh,repair:process.env.DSH_UNIT23_EXPECT_APPROVAL_GAP !== '1',ops}})+'\n',
      encoding:'utf8',
    })).output
    let index = 0
    async function checkFrame(op: string, log: readonly SessionEvent[]) {
      expect(op).toBe(ops[index])
      const row = (slot: Slot) => [asks(log,slot).length === 1, decisions(log,slot)]
      expect({prior:row('prior'),old:row('old'),fresh:row('fresh'),
        effects:await Promise.all((['prior','old','fresh'] as const).map(slot => effects(workspace,slot)))}).toEqual(frames[index++])
    }
    const before = await readDisk()
    await checkFrame('cut',before)
    expect(asks(before, 'old')).toHaveLength(1)
    expect(decisions(before, 'old')).toEqual([])
    const priorDecisions = decisions(before, 'prior')
    expect(priorDecisions).toEqual(hasFresh ? ['allowed-once'] : [])
    const priorEffects = await effects(workspace, 'prior')
    expect(priorEffects).toBe(hasFresh ? 1 : 0)
    expect(turnEnds(before)).toEqual([])
    expect(provider.requests).toEqual(Array.from({ length: hasFresh ? 2 : 1 },
      () => ({ generation: 1, slot: 'old', hasResult: false })))
    const originalEffects = await effects(workspace, 'old')

    stage = 'force-killing the Host and reading the cold history'
    await first.host.crash()
    expect(await readDisk()).toEqual(before)
    const oldOrigin = new URL(first.url).origin
    const second = await boot(2, Number(new URL(first.url).port))
    expect(second.host.pid).not.toBe(first.host.pid)
    expect(new URL(second.url).origin).toBe(oldOrigin)
    const passive = await history(second.rpc)
    await checkFrame('restart',passive)
    expect(passive.slice(0, before.length)).toEqual(before)
    expect(await readDisk()).toEqual(before)

    stage = 'persisting cold recovery and opening a new browser window'
    await submit(second.rpc, 'old', originalRequestId)
    await second.host.flush(sessionId)
    const recovered = await readDisk()
    await checkFrame('adopt',recovered)
    expect(recovered.slice(0, passive.length)).toEqual(passive)
    expect((await second.rpc<{ running: boolean }>('session/state', { sessionId })).running).toBe(false)
    const right = await open(second.url, false)
    await select(right.page)
    await right.page.locator('[data-chat-flow-kind="user"]').getByText(slots.old.prompt, { exact: true })
      .waitFor({ timeout: wait })
    const interrupted = right.page.locator('[data-chat-flow-kind="turn-error"]')
      .getByText(/The DSH process exited before this turn finished/u)
    if (!await interrupted.isVisible()) await expandTurnProcesses(right.page)
    await interrupted.waitFor({ timeout: wait })
    const interruptionShown = await interrupted.isVisible()
    const oldApprovalVisibleAfterReload = await button(right.page, 'old').isVisible()
    const recoveredEffects = await effects(workspace, 'old')
    const coldModelRequestsBeforeWake = provider.requests.filter(request => request.generation === 2).length

    let distinctFreshIdentity = false
    if (hasFresh) {
      stage = 'asking for approval on a new call in the same session'
      await submit(second.rpc, 'fresh', randomUUID())
      const fresh = await right.shown('fresh')
      await second.host.flush(sessionId)
      const withFresh = await readDisk()
      await checkFrame('newAsk',withFresh)
      distinctFreshIdentity = fresh.clientId !== original.clientId && fresh.eventId !== original.eventId
        && fresh.callId !== original.callId && fresh.agentId === original.agentId
        && asks(withFresh, 'fresh')[0]?.data.id !== asks(before, 'old')[0]?.data.id
      expect(asks(withFresh, 'fresh')).toHaveLength(1)
    }

    stage = 'resending the exact held payload from the old browser context to the replacement Host'
    const beforeStale = await readDisk()
    // The held fetch may have been cancelled when the connection died. Send
    // its unmodified body from the still-open old browser context.
    const response = await left.page.request.post(held.url, {
      headers: { 'content-type': 'application/json' }, data: held.body,
    })
    const envelope = await response.json()
    expect(envelope).toMatchObject({ result: { ok: false, error: {
      code: 'gateway/internal', message: 'typert gateway: Remote event result identifies no active event stream',
    } } })
    await held.route.abort('failed').catch(() => {})
    heldRoutes.delete(held.route)
    await second.host.flush(sessionId)
    const afterStale = await readDisk()
    await checkFrame('late',afterStale)
    expect(afterStale).toEqual(beforeStale)
    const effectsAfterStale = await effects(workspace, 'old')
    const freshEffectsAfterStale = await effects(workspace, 'fresh')
    const freshCardPendingAfterStale = hasFresh && await button(right.page, 'fresh').isVisible()

    if (hasFresh) {
      stage = 'settling the fresh approval independently'
      await button(right.page, 'fresh').click({ timeout: wait })
      await right.page.getByText(done, { exact: true }).waitFor({ timeout: wait })
      await expect.poll(async () => (await second.rpc<{ running: boolean }>('session/state', { sessionId })).running,
        { timeout: wait }).toBe(false)
      await second.host.flush(sessionId)
    }
    const final = await readDisk()
    if (hasFresh) await checkFrame('newAllow',final)
    expect(asks(final, 'old')).toEqual(asks(before, 'old'))
    expect(decisions(final, 'old')).toEqual(decisions(recovered, 'old'))
    if (hasFresh) {
      const results = final.filter(event => event.type === 'tool/result')
        .filter(event => event.data.message.toolCallId === slots.fresh.callId)
      expect(results).toHaveLength(1)
      expect(results[0]?.data.message.isError ?? false).toBe(false)
    }
    expect(provider.errors).toEqual([])
    expect(provider.requests.filter(request => request.generation === 2)).toEqual(hasFresh ? [
      { generation: 2, slot: 'fresh', hasResult: false }, { generation: 2, slot: 'fresh', hasResult: true },
    ] : [])
    expect(final.slice(0, recovered.length)).toEqual(recovered)
    const finalOldEffects = await effects(workspace, 'old')
    const finalFreshEffects = await effects(workspace, 'fresh')

    stage = 'force-killing the recovered Host and checking the next restart does not repair approvals again'
    await second.host.crash()
    const third = await boot(3, Number(new URL(first.url).port))
    expect(new Set(hosts.map(host => host.pid)).size).toBe(3)
    expect(await history(third.rpc)).toEqual(final)
    await submit(third.rpc, 'old', originalRequestId)
    await third.host.flush(sessionId)
    const restarted = await readDisk()
    await checkFrame('restart',restarted)
    expect(restarted.slice(0, final.length)).toEqual(final)
    // Opening the session for writing may adopt its latest seed after the
    // fresh turn. It must not append another approval decision or turn repair.
    const adoption = restarted.slice(final.length).map(event => event.type)
    const secondRestartAuditUnchanged = adoption.length <= 1 && adoption.every(type => type === 'session/end-seed')
    expect(secondRestartAuditUnchanged, JSON.stringify(adoption)).toBe(true)
    const priorDecisionPreserved = JSON.stringify(decisions(restarted, 'prior')) === JSON.stringify(priorDecisions)
      && await effects(workspace, 'prior') === priorEffects
    const effectsAfterSecondRestart = [await effects(workspace, 'old'), await effects(workspace, 'fresh')]
    expect(provider.requests.filter(request => request.generation === 3)).toEqual([])

    expect(index).toBe(frames.length)
    const output = {
      originalAsked: asks(before, 'old').length, originalDecisions: decisions(before, 'old'),
      recoveredViewDecisions: decisions(passive, 'old'), recoveredDiskDecisions: decisions(recovered, 'old'),
      secondRestartDecisions: decisions(restarted, 'old'), secondRestartAuditUnchanged,
      priorDecisionPreserved, priorEffects, effectsAfterSecondRestart,
      staleReceipt: 'retired-stream', oldApprovalVisibleAfterReload, interruptionShown, oldTurnEnds: turnEnds(recovered),
      oldToolErrors: recovered.flatMap(event => event.type === 'tool/result' && event.data.message.toolCallId === slots.old.callId
        ? [event.data.error?.code ?? 'success'] : []),
      originalEffects, recoveredEffects, effectsAfterStale, finalOldEffects,
      coldModelRequestsBeforeWake, freshAsked: asks(final, 'fresh').length, distinctFreshIdentity,
      freshDecisionsAfterStale: decisions(afterStale, 'fresh'), freshCardPendingAfterStale, freshEffectsAfterStale,
      finalFreshDecisions: decisions(final, 'fresh'), finalFreshEffects,
      finalTurnEnds: turnEnds(final),
    }
    const binary = process.env.DSH_UNIT23_JUDGE
    if (binary === undefined) throw new Error('Use evidence/approval/unit23-approval-host-crash/run.sh')
    const check = (observation: typeof output) => {
      const result = execFileSync(binary, {
        input: JSON.stringify({ id: 1, input: scenario, output: observation }) + '\n', encoding: 'utf8', timeout: 3000,
      })
      return JSON.parse(result) as { verdict: string; reason?: string }
    }
    stage = 'checking the recovery against the Lean specification'
    const verdict = check(output)
    if (process.env.DSH_UNIT23_EXPECT_APPROVAL_GAP === '1') {
      expect(output.recoveredViewDecisions).toEqual([])
      expect(output.recoveredDiskDecisions).toEqual([])
      expect(output.secondRestartDecisions).toEqual([])
      expect(verdict, JSON.stringify(output)).toMatchObject({
        verdict: 'reject', reason: 'durable approval/asked has no terminal approval/decided after cold recovery',
      })
      // With the sole missing cancellation supplied, the same observations
      // satisfy the rest of the specification. This does not modify the Host.
      expect(check({ ...output, recoveredViewDecisions: ['cancelled'], recoveredDiskDecisions: ['cancelled'],
        secondRestartDecisions: ['cancelled'] }))
        .toMatchObject({ verdict: 'accept' })
    } else {
      expect(verdict, JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
    }
  } catch (error) {
    throw new Error(`Failed while ${stage}: ${String(error)}\n${hosts.map(host => host.log()).join('\n').slice(-5000)}`, { cause: error })
  } finally {
    try {
      await Promise.allSettled([...heldRoutes].map(route => route.abort('failed')))
      await browser?.close()
    } finally {
      try { await Promise.all(hosts.map(host => host.close())) }
      finally {
        try { await provider.close() }
        finally { await rm(world, { recursive: true, force: true }) }
      }
    }
  }
}, 115_000)
