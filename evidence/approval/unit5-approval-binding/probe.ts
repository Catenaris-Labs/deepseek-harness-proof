/**
 * Replay an approval schedule through two real native tool batches, the
 * approval service, and the SDK server's real bidirectional JSON-RPC transport.
 * The test client supplies only the user decisions. The echo tool records
 * invocations in memory, so a successful result cannot stand in for execution.
 */
import { once } from 'node:events'
import { createInterface } from 'node:readline'
import { PassThrough } from 'node:stream'
import { setImmediate } from 'node:timers/promises'
import { Context } from '@deepseek-ai/cordis'
import type { Agent } from '@deepseek-ai/dsh-agent'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { ToolCallId } from '@deepseek-ai/dsh-llm'
import { JsonRpcLineTransport } from '@deepseek-ai/dsh-sdk-protocol'
import type { Session, SessionId } from '@deepseek-ai/dsh-session'
import { defineTool } from '@deepseek-ai/dsh-tools'
import ApprovalService from '@deepseek-ai/dsh-user-approval'
import { MockAdapter } from '../../../upstream/packages/core/agent-loop/tests/mock-adapter.ts'
import { HarnessSdkJsonRpcServer } from '../../../upstream/packages/sdk/server/src/server.ts'

type Slot = 'a' | 'b'
type Action = 'allowed-once' | 'rejected' | 'cancel'
type Answer = { outcome: Exclude<Action, 'cancel'> }
type Plan = 'approveThenCancel' | 'denyThenCancel' | 'cancelThenApprove' | 'cancelThenDeny'

interface Input {
  placement: 'sameSession' | 'differentSessions' | 'sameCallId'
  first: Slot
  planA: Plan
  planB: Plan
  schedule: 'aabb' | 'abab' | 'abba' | 'baab' | 'baba' | 'bbaa'
}

interface Request {
  sessionId: string
  callId: string
  toolName: string
}

interface Execution {
  sessionId: string
  callId: string
  marker: string
}

const actions: Record<Plan, readonly [Action, Action]> = {
  approveThenCancel: ['allowed-once', 'cancel'],
  denyThenCancel: ['rejected', 'cancel'],
  cancelThenApprove: ['cancel', 'allowed-once'],
  cancelThenDeny: ['cancel', 'rejected'],
}

function pendingCall(sessionId: string, callId: string) {
  return {
    sessionId, callId,
    signal: new AbortController(),
    prompted: Promise.withResolvers<void>(),
    answer: Promise.withResolvers<Answer>(),
    result: 'pending',
    settled: Promise.resolve(),
  }
}

async function within<T>(promise: Promise<T>, description: string): Promise<T> {
  let timer: ReturnType<typeof setTimeout> | undefined
  const timeout = new Promise<never>((_, reject) => {
    timer = setTimeout(() => reject(new Error(`Timed out waiting for ${description}`)), 2_000)
  })
  try {
    return await Promise.race([promise, timeout])
  } finally {
    clearTimeout(timer)
  }
}

function readAudit(sessions: readonly Session[]) {
  const asks = new Map<string, Request>()
  const outcomes = new Map<string, string[]>()
  for (const session of sessions) {
    for (const event of session.ownEvents()) {
      if (event.type === 'approval/asked') {
        const { id, callId, toolName } = event.data
        if (callId === undefined || asks.has(id)) throw new Error('Missing call ID or duplicate approval ID in audit')
        asks.set(id, { sessionId: session.id, callId, toolName })
      } else if (event.type === 'approval/decided') {
        const req = asks.get(event.data.id)
        if (req?.sessionId !== session.id) throw new Error('Approval decision has no matching ask in this session')
        const key = JSON.stringify([req.sessionId, req.callId])
        outcomes.set(key, [...(outcomes.get(key) ?? []), event.data.outcome])
      }
    }
  }
  return {
    asks: [...asks.values()].sort((a, b) => a.sessionId.localeCompare(b.sessionId) || a.callId.localeCompare(b.callId)),
    outcomes,
  }
}

async function runCase(input: Input, record: boolean) {
  const calls = {
    a: pendingCall('session-a', 'call-a'),
    b: pendingCall(
      input.placement === 'sameSession' ? 'session-a' : 'session-b',
      input.placement === 'sameCallId' ? 'call-a' : 'call-b',
    ),
  }
  const ctx = new Context()
  const inbound = new PassThrough()
  const outbound = new PassThrough()
  const serverWire = new JsonRpcLineTransport(inbound, outbound)
  const client = new JsonRpcLineTransport(outbound, inbound)
  let server: HarnessSdkJsonRpcServer | undefined
  try {
    await mountAgentLoopTestDependencies(ctx, { workingDirectory: true })
    await ctx.plugin(AgentLoop, { agents: [] })
    await ctx.plugin(ApprovalService)
    ctx.llm.registerAdapter(['mock'], new MockAdapter([]))

    const executions: Execution[] = []
    ctx.tools.register(defineTool({
      name: 'echo',
      description: 'Record a test invocation',
      parameters: { text: { type: 'string' } },
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
      async execute(args, exec) {
        if (exec.agent === undefined || args.text === undefined) throw new Error('Missing execution identity')
        executions.push({ sessionId: exec.agent.session.id, callId: exec.callId, marker: args.text })
        return args.text
      },
    }))
    ctx.on('tools/pre-execute', async () => ({ kind: 'ask' as const }))

    const sdk = new HarnessSdkJsonRpcServer(ctx, serverWire)
    server = sdk
    serverWire.onRequest((method, params) => sdk.handleRequest(method, params))
    const requests: Request[] = []
    client.onRequest((method, params) => {
      const { sessionId, callId, toolName } = params
      if (method !== 'approval/request' || typeof sessionId !== 'string' || typeof callId !== 'string'
        || typeof toolName !== 'string') {
        return Promise.reject(new Error('Unexpected SDK request'))
      }
      requests.push({ sessionId, callId, toolName })
      const call = Object.values(calls).find(call => call.sessionId === sessionId && call.callId === callId)
      if (call === undefined) return Promise.reject(new Error('Unknown approval request'))
      call.prompted.resolve()
      return call.answer.promise
    })
    serverWire.start()
    client.start()
    await within(client.request('initialize', {
      cwd: process.cwd(), provider: 'mock', model: 'mock', approvalRequests: true,
    }), 'SDK initialization')
    const agents = new Map<string, Agent>()
    for (const id of new Set([calls.a.sessionId, calls.b.sessionId])) {
      const sessionId = brandString<SessionId>(id)
      await within(client.request('session/working-directory/get', { sessionId }), `opening ${id}`)
      const agent = ctx.agents.get(sessionId)
      if (agent === undefined) throw new Error(`SDK agent not registered for ${id}`)
      agent.session.append('turn/start', { turn: 1 })
      agents.set(id, agent)
    }

    for (const slot of [input.first, input.first === 'a' ? 'b' : 'a'] as const) {
      const call = calls[slot]
      const agent = agents.get(call.sessionId)
      if (agent === undefined) throw new Error(`Missing agent for ${call.sessionId}`)
      call.settled = ctx.tools.execute({
        agent,
        signal: call.signal.signal,
        calls: [{
          type: 'tool-call', id: brandString<ToolCallId>(call.callId), name: 'echo',
          arguments: JSON.stringify({ text: slot }),
        }],
      }).then(batch => {
        const result = batch.results[0]?.result
        if (result === undefined) throw new Error('Expected a tool result')
        call.result = result.isError ? result.error?.info?.code ?? 'unclassified-error' : 'ok'
      })
      // The schedule awaits completion later. Surface an early infrastructure
      // failure while waiting for the prompt as well.
      await within(Promise.race([
        call.prompted.promise,
        call.settled.then(() => { throw new Error('Tool settled before its approval prompt') }),
      ]), `approval prompt for ${slot}`)
    }

    const sessions = [...agents.values()].map(agent => agent.session)
    const snapshot = () => {
      const { outcomes } = readAudit(sessions)
      const observe = (slot: Slot) => {
        const { sessionId, callId, result } = calls[slot]
        return { outcomes: outcomes.get(JSON.stringify([sessionId, callId])) ?? [], result }
      }
      return {
        a: observe('a'), b: observe('b'),
        executions: executions.toSorted((a, b) => a.marker.localeCompare(b.marker)),
      }
    }
    const steps = [snapshot()]
    const watch = [calls.a, calls.b].map(({ sessionId, callId }) => ({ sessionId, callId }))
    const events = []
    const observed = []
    const seen = new Set<Slot>()
    const plans = { a: input.planA, b: input.planB }
    for (const slot of input.schedule as Iterable<Slot>) {
      const call = calls[slot]
      const action = actions[plans[slot]][seen.has(slot) ? 1 : 0]
      seen.add(slot)
      if (action === 'cancel') {
        call.signal.abort()
      } else {
        // Observe the response on the server's input, even if its receiver
        // has already withdrawn this request and will discard the response.
        const delivered = once(inbound, 'data')
        call.answer.resolve({ outcome: action })
        const [frame] = await within(delivered, `wire response for ${slot}`)
        if (JSON.parse(String(frame)).result?.outcome !== action) throw new Error('Unexpected approval wire response')
      }
      await within(call.settled, `tool completion for ${slot}`)
      await setImmediate()
      const after = snapshot()
      steps.push(after)
      if (record) {
        events.push({
          key: { sessionId: call.sessionId, callId: call.callId }, watch,
          decision: action === 'allowed-once' ? 'allowed' : action === 'cancel' ? 'cancelled' : 'rejected',
        })
        // Keep every decision in the journal; duplicated decisions must fail replay.
        observed.push([after.a.outcomes, after.b.outcomes])
      }
    }
    if (record) return { name: Object.values(input).join('/'), input: { steps: events }, output: { steps: observed } }
    return { requests, asks: readAudit(sessions).asks, steps }
  } finally {
    for (const call of Object.values(calls)) {
      call.signal.abort()
      call.answer.resolve({ outcome: 'rejected' })
    }
    try {
      await Promise.allSettled(Object.values(calls).map(call => call.settled))
      await server?.shutdown()
    } finally {
      client.close()
      serverWire.close()
      inbound.destroy()
      outbound.destroy()
      await ctx.fiber.dispose()
    }
  }
}

for await (const line of createInterface({ input: process.stdin, crlfDelay: Infinity })) {
  if (!line.trim()) continue
  const { id, input } = JSON.parse(line) as { id: number, input: Input }
  try {
    const record = process.argv.includes('--record')
    const output = await runCase(input, record)
    process.stdout.write(JSON.stringify(record ? output : { id, output }) + '\n')
  } catch (error) {
    process.stdout.write(JSON.stringify({ id, error: String(error) }) + '\n')
  }
}
