import { execFileSync, spawn, type ChildProcess } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, readFile, readdir, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer, type ServerResponse } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type { SessionState } from '@deepseek-ai/dsh-api-session-controller/types'
import { REPO_ROOT } from './support.ts'

const limit = 17_000
const effectFile = 'u21-effects.txt'
const leadPrompt = 'U21_LEAD'
const queuedPrompt = 'U21_QUEUED'
const claimedPrompt = 'U21_CLAIMED'
const toolPrompt = 'U21_TOOL'
const wakePrompt = 'U21_WAKE'
const prompts = new Set([leadPrompt, queuedPrompt, claimedPrompt, toolPrompt, wakePrompt])
const completion = 'U21_RESUMED_TURN_DONE'
const prior = 'u21-prior'
const target = 'u21-target'
const tail = 'u21-tail'
const toolIds = [prior, target, tail]

const cases = [
  { name: 'recover a durably queued prompt while an earlier turn was live', scenario: 'queued', boundary: 'flushed' },
  { name: 'recover a claimed prompt that has no durable user message', scenario: 'claimed', boundary: 'claimed-before-user-message' },
  { name: 'kill after tool/call and before the target Bash runs', scenario: 'beforeEffect', boundary: 'recorded-before-bash' },
  { name: 'kill after the target Bash writes but before tool/result', scenario: 'afterEffect', boundary: 'bash-returned-before-result' },
  { name: 'kill after tool results are durable but before turn/end', scenario: 'afterResult', boundary: 'results-captured-before-turn-end' },
] as const
type Scenario = typeof cases[number]['scenario']
type Pair = [string, string]
type RequestHistory = { users: string[]; results: Pair[]; generation: number }
type ModelMessage = { role: string; content: { type: string; text?: string; tool_use_id?: string; content?: unknown }[] }
type Ipc = { type: string; boundary?: string; sessionId?: string; error?: string }

function textBlocks(content: unknown): string {
  if (typeof content === 'string') return content
  if (!Array.isArray(content)) return ''
  return content.flatMap(block => block?.type === 'text' && typeof block.text === 'string' ? [block.text] : []).join('\n')
}

function classifyResult(text: string): string {
  if (text.includes('outcome is unknown') || text.includes('Its outcome is unknown')) return 'TOOL_OUTCOME_UNKNOWN'
  if (text.includes('before the Harness recorded it as started')) return 'TOOL_NOT_STARTED'
  return /\bU21_OUTPUT_(prior|target|tail)\b/u.exec(text)?.[1] ?? text
}

function data(...events: object[]): string {
  return events.map(event => `data: ${JSON.stringify(event)}\n\n`).join('')
}

function start() {
  return data({ type: 'message_start', message: { id: 'unit21-fixture', model: 'deepseek-v4-flash',
    usage: { input_tokens: 22, output_tokens: 0 } } })
}

function finish(reason: 'tool_use' | 'end_turn') {
  return data({ type: 'message_delta', delta: { stop_reason: reason }, usage: { output_tokens: 5 } }, { type: 'message_stop' })
}

function replyText(text: string, complete = true) {
  const block = data({ type: 'content_block_start', index: 0, content_block: { type: 'text', text } })
  return start() + block + (complete ? data({ type: 'content_block_stop', index: 0 }) + finish('end_turn') : '')
}

function bashCalls(ids: readonly string[], workspace: string) {
  return start() + ids.map((id, index) => {
    const label = id.slice('u21-'.length)
    const command = `printf '%s\\n' ${label} >> ${effectFile} && printf '%s\\n' U21_OUTPUT_${label}`
    return data(
      { type: 'content_block_start', index, content_block: { type: 'tool_use', id, name: 'bash', input: {} } },
      { type: 'content_block_delta', index, delta: { type: 'input_json_delta',
        partial_json: JSON.stringify({ command, workdir: workspace, description: `Write the temporary ${label} fixture marker` }) } },
      { type: 'content_block_stop', index },
    )
  }).join('') + finish('tool_use')
}

async function localProvider(scenario: Scenario, workspace: string) {
  const requests: RequestHistory[] = []
  const errors: string[] = []
  let generation = 0
  let liveLead: ServerResponse | undefined
  let leadClosed = false
  const server = createServer(async (request, response) => {
    try {
      if (request.method !== 'POST' || !request.url?.endsWith('/messages')) {
        response.writeHead(404).end()
        return
      }
      let body = ''
      for await (const chunk of request) body += String(chunk)
      const parsed = JSON.parse(body) as { tools?: { name: string }[]; messages?: ModelMessage[] }
      const isMain = parsed.tools?.some(tool => tool.name === 'bash')
      response.writeHead(200, { 'content-type': 'text/event-stream' })
      if (!isMain) {
        response.end(replyText('Cold recovery fixture'))
        return
      }
      const userBlocks = (parsed.messages ?? []).filter(message => message.role === 'user').flatMap(message => message.content)
      const users = userBlocks.flatMap(block => block.type === 'text' && block.text !== undefined && prompts.has(block.text)
        ? [block.text] : [])
      const results: Pair[] = userBlocks.flatMap(block => block.type === 'tool_result' && block.tool_use_id !== undefined
        ? [[block.tool_use_id, classifyResult(textBlocks(block.content))]] : [])
      requests.push({ users, results, generation })
      if (generation !== 1) {
        response.end(replyText(completion))
      } else if (scenario === 'queued' && users.at(-1) === leadPrompt) {
        liveLead = response
        response.on('close', () => { leadClosed = true })
        response.write(replyText('Uncommitted lead response before the crash.', false))
      } else if (users.at(-1) === toolPrompt && results.length === 0) {
        response.end(bashCalls([prior], workspace))
      } else if (users.at(-1) === toolPrompt && results.length === 1) {
        response.end(bashCalls([target, tail], workspace))
      } else {
        throw new Error(`Unexpected main request in original Host: ${JSON.stringify({ users, results })}`)
      }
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
  if (address === null || typeof address === 'string') throw new Error('Loopback provider did not bind')
  return {
    baseURL: `http://127.0.0.1:${address.port}`, requests, errors,
    get leadOpen() { return liveLead !== undefined && !leadClosed },
    get leadClosed() { return leadClosed },
    useGeneration(next: number) { generation = next },
    async close() {
      liveLead?.destroy()
      const closed = new Promise<void>((resolve, reject) => server.close(error => error ? reject(error) : resolve()))
      server.closeAllConnections()
      await closed
    },
  }
}

class RealHost {
  readonly pid: number
  readonly messages: Ipc[] = []
  readonly ready: Promise<string>
  private readonly exited: Promise<{ code: number | null; signal: NodeJS.Signals | null }>
  private output = ''

  constructor(private readonly child: ChildProcess) {
    if (child.pid === undefined) throw new Error('The test Host did not start')
    this.pid = child.pid
    const readiness = Promise.withResolvers<string>()
    const receive = (chunk: Buffer) => {
      this.output += String(chunk)
      const match = /dsh web: (http:\/\/[^\s]+)/u.exec(this.output)?.[1]
      if (match !== undefined) readiness.resolve(match)
    }
    child.stdout?.on('data', receive)
    child.stderr?.on('data', receive)
    child.on('message', message => { this.messages.push(message as Ipc) })
    child.once('error', error => readiness.reject(error))
    this.exited = new Promise(resolve => {
      child.once('exit', (code, signal) => {
        readiness.reject(new Error(`The Host exited before readiness (${code}, ${signal})\n${this.log()}`))
        resolve({ code, signal })
      })
    })
    const timer = setTimeout(() => readiness.reject(new Error(`Timed out launching test Host\n${this.log()}`)), 30_000)
    this.ready = readiness.promise.finally(() => clearTimeout(timer))
  }

  log(): string { return this.output.replace(/([?&]token=)[^\s&]+/gu, '$1<redacted>') }

  async flush(sessionId: string) {
    const from = this.messages.length
    this.child.send({ type: 'flush', sessionId })
    await expect.poll(() => this.messages.slice(from).find(message => message.sessionId === sessionId
      && (message.type === 'flushed' || message.type === 'flush-error')), { timeout: limit }).toMatchObject({ type: 'flushed' })
  }

  async crash() {
    if (!this.child.kill('SIGKILL')) throw new Error(`Did not signal the test child ${this.pid}`)
    expect(await this.exited).toEqual({ code: null, signal: 'SIGKILL' })
  }

  async close() {
    if (this.child.exitCode !== null || this.child.signalCode !== null) return
    const timer = setTimeout(() => this.child.kill('SIGKILL'), 6_000)
    try {
      this.child.kill('SIGTERM')
      await this.exited
    } finally {
      clearTimeout(timer)
    }
  }
}

function launch(world: string, modelURL: string, checkpoint: Scenario | 'none'): RealHost {
  const child = spawn(process.execPath, [
    join(REPO_ROOT, 'apps/cli/lib/bin.js'), '--profile', 'web',
    '--patch', join(world, 'crash.overlay.yml'), '--no-open', '--port', '0',
  ], {
    cwd: world,
    env: { ...process.env, NODE_OPTIONS: '', DSH_HOME: join(world, 'home'), DSH_AGENTS_HOME: join(world, 'agents'),
      DSH_TELEMETRY_DISABLED: '1', DEEPSEEK_API_KEY: 'unit21-local-test', DEEPSEEK_BASE_URL: modelURL,
      DSH_UNIT21_CHECKPOINT: checkpoint },
    stdio: ['ignore', 'pipe', 'pipe', 'ipc'],
  })
  return new RealHost(child)
}

async function authenticate(url: string) {
  const login = await fetch(url, { redirect: 'manual' })
  const cookie = login.headers.get('set-cookie')?.split(';', 1)[0]
  if (login.status !== 303 || cookie === undefined) throw new Error('The test Web Host did not issue an authentication cookie')
  return async <T>(endpoint: string, request: object): Promise<T> => {
    const response = await fetch(new URL(`/api/${endpoint}`, url), {
      method: 'POST', headers: { 'content-type': 'application/json', cookie },
      body: JSON.stringify({ type: 'client-request', rpcId: randomUUID(), method: endpoint, payload: { args: { request } } }),
      signal: AbortSignal.timeout(limit),
    })
    const result = await response.json() as { result: { ok: true; value: T } | { ok: false; error: { code: string; message: string } } }
    if (!result.result.ok) throw new Error(`${endpoint}: ${result.result.error.code} ${result.result.error.message}`)
    return result.result.value
  }
}

async function physicalLog(root: string, id: string): Promise<SessionEvent[]> {
  const entries = await readdir(root, { recursive: true, withFileTypes: true })
  const candidates = []
  for (const entry of entries) {
    if (!entry.isFile() || !entry.name.endsWith('.jsonl')) continue
    const text = await readFile(join(entry.parentPath, entry.name), 'utf8')
    const [first, ...rows] = text.trimEnd().split('\n')
    if (first === undefined) continue
    const header = JSON.parse(first) as { type: string; id?: string }
    if (header.type === 'session' && header.id === id) candidates.push(rows)
  }
  if (candidates.length !== 1) throw new Error(`Expected one active physical log for session ${id}, found ${candidates.length}`)
  return candidates[0]!.map(row => JSON.parse(row) as SessionEvent)
}

async function fileEffects(workspace: string): Promise<string[]> {
  try {
    return (await readFile(join(workspace, effectFile), 'utf8')).trimEnd().split('\n')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return []
    throw error
  }
}

function userMarkers(log: readonly SessionEvent[]): string[] {
  return log.flatMap(event => event.type === 'user/message' && event.data.source.kind === 'user'
    ? event.data.content.flatMap(block => block.type === 'text' ? [block.text] : []) : [])
}

function outcomeRows(log: readonly SessionEvent[]): Pair[] {
  return log.flatMap(event => event.type === 'tool/result'
    ? [[event.data.message.toolCallId, event.data.error?.code ?? classifyResult(textBlocks(event.data.message.content))]] : [])
}

function turnEndKinds(log: readonly SessionEvent[]): string[] {
  return log.flatMap(event => event.type === 'turn/end' ? [event.data.reason.kind] : [])
}

it.each(cases)('$name', async ({ scenario, boundary }) => {
  const world = await realpath(await mkdtemp(join(tmpdir(), 'dsh-unit21-crash-')))
  const workspace = join(world, 'workspace')
  const persistenceRoot = join(world, 'sessions')
  const provider = await localProvider(scenario, workspace)
  const children: RealHost[] = []
  const expectClaimLoss = scenario === 'claimed' && process.env.DSH_UNIT21_EXPECT_CLAIM_LOSS === '1'
  const hasRecoverableInput = scenario === 'queued' || (scenario === 'claimed' && !expectClaimLoss)
  let stage = 'launching the isolated original Host'
  try {
    const fixture = process.env.DSH_UNIT21_FIXTURE
    if (fixture === undefined) throw new Error('Run this suite through unit21-host-crash-recovery/run.sh')
    await mkdir(workspace)
    await copyFile(fixture, join(world, 'crash-barrier.mjs'))
    await writeFile(join(world, 'crash.overlay.yml'), `- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(persistenceRoot)}
    compression: none
- id: session-log-deepseek
  config:
    enabled: false
- id: session-title-llm
  disabled: true
- insert:
    - id: unit21-crash-barrier
      name: ./crash-barrier.mjs
`)
    async function startHost(generation: number, checkpoint: Scenario | 'none') {
      provider.useGeneration(generation)
      const host = launch(world, provider.baseURL, checkpoint)
      children.push(host)
      return { host, rpc: await authenticate(await host.ready) }
    }

    const first = await startHost(1, scenario)
    const { workspace: created } = await first.rpc<{ workspace: { id: string } }>('workspace/create', { path: workspace })
    const { sessionId } = await first.rpc<{ sessionId: string }>('session/create', { workspaceId: created.id })
    const address = { kind: 'session', sessionId }
    type Rpc = typeof first.rpc
    async function prompt(rpc: Rpc, content: string, requestId: string) {
      return rpc<{ accepted: boolean }>('session/prompt', { sessionId, requestId, mode: 'queue',
        content: [{ type: 'text', text: content }] })
    }
    async function history(rpc: Rpc) {
      const response = await rpc<{ records: { type: string; event: SessionEvent }[]; hasMore: boolean }>(
        'session/events', { address, maxMessages: 80 },
      )
      expect(response.hasMore).toBe(false)
      expect(response.records.every(record => record.type === 'event')).toBe(true)
      return response.records.map(record => record.event)
    }
    const originalId = randomUUID()
    const originalPrompt = scenario === 'queued' ? queuedPrompt : scenario === 'claimed' ? claimedPrompt : toolPrompt
    if (scenario === 'queued') {
      expect(await prompt(first.rpc, leadPrompt, randomUUID())).toEqual({ accepted: true })
      await expect.poll(() => provider.leadOpen, { timeout: limit }).toBe(true)
    }
    expect(await prompt(first.rpc, originalPrompt, originalId)).toEqual({ accepted: true })
    stage = 'capturing the physically durable crash prefix and external effects'
    if (scenario === 'queued') {
      await first.host.flush(sessionId)
    } else {
      await expect.poll(() => first.host.messages.find(message => message.type === 'checkpoint')?.boundary,
        { timeout: limit }).toBe(boundary)
      expect(first.host.messages.find(message => message.type === 'checkpoint')?.sessionId).toBe(sessionId)
    }
    const before = await physicalLog(persistenceRoot, sessionId)
    const beforeEffects = await fileEffects(workspace)
    const knownEffects = scenario === 'afterResult' ? ['prior', 'target', 'tail']
      : scenario === 'afterEffect' ? ['prior', 'target'] : scenario === 'beforeEffect' ? ['prior'] : []
    expect(beforeEffects, JSON.stringify(outcomeRows(before))).toEqual(knownEffects)
    expect(turnEndKinds(before)).toEqual([])
    expect(before.filter(event => event.type === 'turn/start')).toHaveLength(1)
    const originalMessage = before.flatMap(event => event.type === 'agent/inbox/spliced' ? event.data.inserted : [])
      .filter(message => message.source.kind === 'user' && 'rpcId' in message.source && message.source.rpcId === originalId)
    expect(originalMessage).toHaveLength(1)
    const originalMessageId = originalMessage[0]!.id
    if (scenario === 'queued' || scenario === 'claimed') {
      expect(before.filter(event => event.type === 'user/message' && event.data.id === originalMessageId)).toHaveLength(0)
      const inbox: string[] = []
      const removed: string[] = []
      for (const event of before) {
        if (event.type !== 'agent/inbox/spliced' || event.data.target !== 'next-turn') continue
        removed.push(...inbox.splice(event.data.start, event.data.removedCount ?? 0,
          ...event.data.inserted.map(message => message.id)))
      }
      expect(removed.filter(id => id === originalMessageId)).toHaveLength(scenario === 'claimed' ? 1 : 0)
      expect(inbox.includes(originalMessageId)).toBe(scenario === 'queued')
      if (scenario === 'claimed') expect(before.filter(event => event.type === 'step/start')).toHaveLength(0)
    } else {
      const recorded = before.filter(event => event.type === 'tool/call').map(event => event.data.callId)
      expect(recorded).toEqual(scenario === 'afterResult' ? toolIds : [prior, target])
      expect(outcomeRows(before).map(([callId]) => callId)).toEqual(scenario === 'afterResult' ? toolIds : [prior])
      const assistantCalls = before.flatMap(event => event.type === 'assistant/message'
        ? event.data.message.content.flatMap(block => block.type === 'tool-call' ? [block.id] : []) : [])
      expect(assistantCalls).toEqual(toolIds)
    }

    stage = 'SIGKILL then passive read and writable recovery in a fresh Host'
    await first.host.crash()
    expect(await physicalLog(persistenceRoot, sessionId)).toEqual(before)
    if (scenario === 'queued') await expect.poll(() => provider.leadClosed, { timeout: limit }).toBe(true)
    const second = await startHost(2, 'none')
    expect(second.host.pid).not.toBe(first.host.pid)
    expect((await second.rpc<SessionState>('session/state', { sessionId })).active).toBe(false)
    const passive = await history(second.rpc)
    const passiveReadPreservedDisk = JSON.stringify(await physicalLog(persistenceRoot, sessionId)) === JSON.stringify(before)
    expect(turnEndKinds(passive)).toEqual(['interrupted'])
    const receipt = await prompt(second.rpc, originalPrompt, originalId)
    await second.host.flush(sessionId)
    const recovered = await physicalLog(persistenceRoot, sessionId)
    expect(recovered.slice(0, passive.length)).toEqual(passive)
    // Active adoption appends the ordinary seed marker after the synthetic
    // closers. The passive view materializes only the closers in memory.
    expect(recovered.slice(passive.length).map(event => event.type)).toEqual(['session/end-seed'])
    const prefixUnchanged = JSON.stringify(recovered.slice(0, before.length)) === JSON.stringify(before)
    const repair = recovered.slice(before.length, passive.length)
    const codes = repair.filter(event => event.type === 'tool/result')
    for (const event of codes) {
      if (event.data.error?.code === 'TOOL_OUTCOME_UNKNOWN') {
        const originalCall = before.find(entry => entry.type === 'tool/call' && entry.data.callId === event.data.message.toolCallId)
        expect(event.sourceEventSeqs).toEqual([originalCall?.seq])
      } else {
        expect(event.data.error?.code).toBe('TOOL_NOT_STARTED')
        expect(event.sourceEventSeqs).toBeUndefined()
      }
    }
    const queueRepair = scenario === 'claimed' && !expectClaimLoss ? ['agent/inbox/spliced'] : []
    expect(repair.map(event => event.type)).toEqual([
      ...codes.map(() => 'tool/result'), ...queueRepair, ...(scenario === 'claimed' ? [] : ['step/end']), 'turn/end',
    ])
    if (queueRepair.length > 0) {
      expect(repair[0]).toMatchObject({
        type: 'agent/inbox/spliced', data: { target: 'next-turn', start: 0, inserted: originalMessage },
      })
    }
    const originalSeq = before.at(-1)!.seq
    expect(repair.map(event => event.seq)).toEqual(repair.map((_, index) => originalSeq + index + 1))
    const state = await second.rpc<SessionState>('session/state', { sessionId })
    expect(state).toMatchObject({ active: true, running: false })
    const recoveredQueue = state.queue?.flatMap(message =>
      message.content.flatMap(block => typeof block === 'object' && block !== null && 'type' in block
        && block.type === 'text' && 'text' in block && typeof block.text === 'string' ? [block.text] : [])) ?? []
    if (hasRecoverableInput) expect(state.queue).toMatchObject([{ id: originalMessageId, rpcId: originalId }])
    const recoveredEffects = await fileEffects(workspace)

    stage = 'crashing the repaired Host and reopening without replay'
    await second.host.crash()
    const third = await startHost(3, 'none')
    expect(new Set(children.map(child => child.pid)).size).toBe(3)
    expect(await history(third.rpc)).toEqual(recovered)
    expect(await prompt(third.rpc, originalPrompt, originalId)).toEqual({ accepted: true })
    await third.host.flush(sessionId)
    const repairIdempotent = JSON.stringify(await physicalLog(persistenceRoot, sessionId)) === JSON.stringify(recovered)
    const restartModelRequests = provider.requests.filter(request => request.generation !== 1).length

    stage = 'checking the model receives the repaired history only when explicitly woken'
    expect(await prompt(third.rpc, wakePrompt, randomUUID())).toEqual({ accepted: true })
    await expect.poll(() => provider.requests.some(request => request.generation === 3 && request.users.at(-1) === wakePrompt),
      { timeout: limit }).toBe(true)
    await expect.poll(async () => (await third.rpc<SessionState>('session/state', { sessionId })).running,
      { timeout: limit }).toBe(false)
    await third.host.flush(sessionId)
    const last = await physicalLog(persistenceRoot, sessionId)
    const fresh = provider.requests.filter(request => request.generation === 3)
    expect(fresh.map(request => request.users.at(-1))).toEqual(hasRecoverableInput ? [originalPrompt, wakePrompt] : [wakePrompt])
    if (hasRecoverableInput) {
      const admissions = last.filter(event => event.type === 'user/message' && event.data.source.kind === 'user'
        && 'rpcId' in event.data.source && event.data.source.rpcId === originalId)
      expect(admissions).toHaveLength(1)
      expect(admissions[0]?.data).toEqual(originalMessage[0])
      expect(await prompt(third.rpc, originalPrompt, originalId)).toEqual({ accepted: true })
      await third.host.flush(sessionId)
      expect(await physicalLog(persistenceRoot, sessionId)).toEqual(last)
      expect(provider.requests.filter(request => request.generation === 3)).toEqual(fresh)
    }
    expect(outcomeRows(last)).toEqual(outcomeRows(recovered))
    expect(turnEndKinds(last)).toEqual(['interrupted', ...fresh.map(() => 'completed')])
    expect(last.slice(0, recovered.length)).toEqual(recovered)
    expect(provider.errors).toEqual([])
    const next = fresh.at(-1)!
    const output = {
      beforeEffects, recoveredEffects, afterWakeEffects: await fileEffects(workspace), beforeUsers: userMarkers(before),
      lastUsers: userMarkers(last), recoveredQueue, recoveredResults: outcomeRows(recovered),
      nextModelUsers: next.users, nextModelResults: next.results, repairEnds: turnEndKinds(recovered),
      passiveReadPreservedDisk, prefixUnchanged, repairIdempotent, sameRequestAccepted: receipt.accepted,
      restartModelRequests, crashes: 2,
    }
    const binary = process.env.DSH_HOST_CRASH_RECOVERY_LEAN
    if (binary === undefined) throw new Error('Run this suite through unit21-host-crash-recovery/run.sh')
    const verdict = execFileSync(binary, {
      input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
    })
    if (expectClaimLoss) {
      // The baseline currently acknowledges the duplicate but loses the work.
      // An explicit regression assertion distinguishes this counterexample
      // from a fixture or a different, accidental Lean mismatch.
      expect(recoveredQueue).toEqual([])
      expect(userMarkers(last)).toEqual([wakePrompt])
      expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({
        verdict: 'reject', reason: 'a durably accepted prompt without a user/message must remain recoverable',
      })
    } else {
      expect(JSON.parse(verdict), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
    }
  } catch (error) {
    throw new Error(`Failed while ${stage}: ${String(error)}\n${children.map(child => child.log()).join('\n').slice(-6500)}`, { cause: error })
  } finally {
    try {
      await Promise.all(children.map(child => child.close()))
    } finally {
      try {
        await provider.close()
      } finally {
        await rm(world, { recursive: true, force: true })
      }
    }
  }
}, 130_000)
