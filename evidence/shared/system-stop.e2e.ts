// Runs inside the upstream Web Host composition. A parallel tool holds the
// turn open so a pending approval can be cancelled before the child drains.
import { appendFile } from 'node:fs/promises'
import { setImmediate as drain } from 'node:timers/promises'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { StreamChunk } from '@deepseek-ai/dsh-llm'
import type { JobHandle, JobOutcome } from '@deepseek-ai/dsh-jobs'
import type { SessionId } from '@deepseek-ai/dsh-session'
import { defineTool } from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-subagent'
import { setApprovalPolicy } from '@deepseek-ai/dsh-user-approval'
import { MockAdapter, textResponse, toolCallResponse } from '../../../packages/core/agent-loop/tests/mock-adapter.ts'
import { launchWebScaffold } from './scaffold.ts'

const probe = 'system_approval_probe'
const hold = 'system_drain_probe'
const callId = 'approval-call'
const value = 'VALUE_DRAIN'
type Action = 'answer' | 'deny' | 'finish' | 'stop' | 'policyReject'
function stopSchedules(): Action[][] {
  const cases: Action[][] = []
  for (const first of ['answer', 'deny', 'finish', 'policyReject'] as const) {
    for (let before = 0; before <= 3; before++) {
      for (let between = 0; between <= 3 - before; between++) {
        for (let after = 0; after <= 3 - before - between; after++) {
          // Draining a pending child needs either a decision or a stop.
          // The default-policy decision is already durable at fixture entry.
          if ((first === 'finish' && before === 0) || (first === 'policyReject' && before > 0)) continue
          const stops = (n: number): Action[] => Array.from({ length: n }, () => 'stop')
          cases.push([...stops(before), first, ...stops(between),
            first === 'finish' ? 'answer' : 'finish', ...stops(after)])
        }
      }
    }
  }
  return cases
}

function batch(): StreamChunk[] {
  const first = toolCallResponse('held-call', hold, {}).filter(c => c.type !== 'usage' && c.type !== 'finish')
  const second = toolCallResponse(callId, probe, {}).map(c => 'index' in c ? { ...c, index: 1 } : c)
  return [...first, ...second]
}

for (const steps of stopSchedules()) it(steps.join(' → '), async () => {
  const defaultPolicy = steps[0] === 'policyReject'
  const host = await launchWebScaffold({ compareReplaySession: false })
  const reply = Promise.withResolvers<'allowed-once' | 'rejected'>()
  const returned = Promise.withResolvers<void>()
  const gate = Promise.withResolvers<void>()
  let pending = false
  const turnSignals = new Map<SessionId, AbortSignal>()
  // One stop-before-drain control keeps an owned producer alive independently of the tool.
  const checkJob = steps.join('-') === 'stop-answer-finish'
  const jobDone = Promise.withResolvers<JobOutcome>()
  let producer: JobHandle | undefined
  let launchSignal: AbortSignal | undefined
  let jobCancels = 0
  let entered = false
  let allowedEntries = 0
  try {
    const ctx = host.ctx
    if (checkJob) ctx.jobs.attachController('shared-session-regression')
    const parentId = brandString<SessionId>('system-stop-parent')
    const provider = 'system-stop'
    const model = new MockAdapter([batch(), options => {
      if (options.sessionId === parentId) return textResponse('Received')
      const result = options.messages.find(m => m.role === 'tool' && m.toolCallId === 'held-call')
      const actual = result?.content.find(b => b.type === 'text')?.text
      if (!actual?.includes(value)) throw new Error('Child did not receive the drain result')
      return textResponse(value)
    }, textResponse('Received')])
    ctx.effect(() => ctx.llm.registerAdapter([provider], model), 'system-stop model')
    ctx.tools.register(defineTool({ name: hold, description: 'Wait for the test to release the batch.',
      parameters: {}, isConcurrencySafe: () => true,
      output: { schema: { type: 'string' }, render: (_args, v) => [{ type: 'text', text: v }] },
      async execute(_args, exec) {
        if (checkJob) {
          if (!exec.agent) throw new Error('Expected a live owner')
          launchSignal = exec.signal
          ctx.jobs.start({ owner: exec.agent.id, kind: 'bash', label: 'Detached stop regression',
            toolCall: { callId: exec.callId, rootCallId: exec.rootCallId },
            run(handle) {
              producer = handle
              return { done: jobDone.promise, cancel() { jobCancels++; jobDone.resolve({ status: 'killed' }) } }
            },
          })
        }
        entered = true
        await gate.promise
        return value
      },
    }))
    ctx.tools.register(defineTool({ name: probe, description: 'Record whether approval permitted entry.',
      parameters: {}, isConcurrencySafe: () => true,
      async execute() { allowedEntries++; return 'Approved' },
      output: { schema: { type: 'string' }, render: (_args, v) => [{ type: 'text', text: v }] },
    }))
    ctx.on('agent/request', (req, next) => {
      if (req.agent.id !== parentId && req.step === 1) {
        turnSignals.set(req.agent.id, req.signal)
        expect(ctx.approval.overrideOf(req.agent.session)).toBe('never')
        if (!defaultPolicy) setApprovalPolicy(req.agent.session, 'ask')
      }
      return next()
    })
    ctx.on('tools/pre-execute', (e, next) => e.name === probe
      ? Promise.resolve({ kind: 'ask' as const }) : next(), { prepend: true })
    ctx.on('approval/request', async (req, next) => {
      if (req.toolName !== probe) return next()
      pending = true
      const result = await reply.promise
      returned.resolve()
      return result
    }, { prepend: true })
    const parent = (await ctx.agents.create({ sessionId: parentId, meta: { cwd: host.workspaceCwd },
      agentOptions: { provider, model: 'fixture' } })).agent
    const child = await ctx.subagents.startActivation({
      provider: 'spawn', parent, delivery: 'parent', label: 'Check approval', signal: new AbortController().signal,
      agentOptions: { provider, model: 'fixture' }, prompt: [{ type: 'text', text: 'Run both checks.' }],
    })
    const session = ctx.agents.get(child.childId)!.session
    await expect.poll(() => entered, { timeout: 5000 }).toBe(true)
    if (defaultPolicy) {
      await expect.poll(() => session.ownEvents().some(e => e.type === 'approval/decided'),
        { timeout: 5000 }).toBe(true)
    } else {
      await expect.poll(() => turnSignals.has(child.childId) && pending, { timeout: 5000 }).toBe(true)
    }
    const signal = turnSignals.get(child.childId)
    if (!signal) throw new Error('Child turn signal missing')
    const asks = session.ownEvents().filter(e => e.type === 'approval/asked')
    expect(asks.map(e => e.data.callId)).toEqual([callId])
    const key = { sessionId: child.childId, callId }
    function observe() {
      const events = session.ownEvents()
      const decisions = events.flatMap(e => e.type === 'approval/decided' ? [e.data] : [])
      for (const d of decisions) expect(d.id).toBe(asks[0]!.data.id)
      const ends = events.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : [])
      expect(ends.length).toBeLessThanOrEqual(1)
      const phase = ends[0] ?? (signal.aborted ? 'stopping' : 'running')
      const notices = parent.session.ownEvents().flatMap(e =>
        e.type === 'user/message' && e.data.source.kind === 'subagent-settled'
          ? [{ sender: e.data.source.senderSessionId, reason: e.data.source.stopReason,
            values: e.data.content.flatMap(c => c.type === 'text' ? c.text.match(/VALUE_\w+/g) ?? [] : []) }] : [])
      return { decisions: decisions.map(d => d.outcome), phase, notices }
    }
    if (!defaultPolicy) expect(observe()).toEqual({ decisions: [], phase: 'running', notices: [] })
    const snapshots = []
    const jobSteps: string[] = []
    const jobFrames: { stopped: boolean, status: string, chunks: string[] }[] = []
    function captureJob(step: string) {
      if (!producer || !launchSignal) throw new Error('Missing job or launching invocation')
      const view = ctx.jobs.get(producer.id, child.childId)
      expect(view.owner).toBe(child.childId)
      expect(view.id).toBe(producer.id)
      expect(jobCancels).toBe(0)
      jobSteps.push(step)
      jobFrames.push({ stopped: launchSignal.aborted, status: view.status,
        chunks: ctx.jobs.readAt(producer.id, 0, child.childId).chunks.map(c => c.text) })
    }
    if (checkJob) captureJob('start')
    for (const op of steps) {
      if (op === 'stop') expect(ctx.subagents.interruptByUser(child.childId).accepted).toBe(true)
      if (checkJob && op === 'stop') {
        if (!producer) throw new Error('Owned job did not register before stop')
        expect(signal.aborted).toBe(true)
        captureJob('stop')
        producer.append('')
        captureJob('empty')
        producer.append('after turn stop')
        captureJob('late')
        jobDone.resolve({ status: 'completed' })
        await expect.poll(() => ctx.jobs.get(producer!.id, child.childId).status).toBe('completed')
        captureJob('complete')
        producer.append('after job settlement')
        captureJob('settledAppend')
        await appendFile(process.env.DSH_JOB_RECORDING!, JSON.stringify({
          input: { steps: jobSteps }, output: { steps: jobFrames },
        }) + '\n')
      }
      if (op === 'answer' || op === 'deny') {
        reply.resolve(op === 'answer' ? 'allowed-once' : 'rejected')
        await returned.promise
        // In the allow-first controls, dispatch has started before the next
        // scheduled operation. A later answer has no body entry to wait for.
        if (steps[0] === 'answer') await expect.poll(() => allowedEntries, { timeout: 5000 }).toBe(1)
      }
      if (op === 'finish') {
        gate.resolve()
        await child.result
        await expect.poll(() => observe().notices.length, { timeout: 5000 }).toBe(1)
      }
      // Sample after the operation's continuations have had an event-loop turn.
      await drain()
      snapshots.push(observe())
    }
    expect(pending).toBe(!defaultPolicy)
    await parent.whenIdle()
    await drain()
    expect(observe()).toEqual(snapshots.at(-1))
    expect(allowedEntries).toBe(steps[0] === 'answer' ? 1 : 0)
    // Every durable state this run passed through is a record prefix of these final logs.
    if (process.env.DSH_SESSION_DUMP) {
      for (const [role, log] of [['parent', parent.session], ['child', session]] as const) {
        expect(Number(log.inheritedEventCount)).toBe(0)
        await appendFile(process.env.DSH_SESSION_DUMP, JSON.stringify({
          source: `system-stop:${steps.join('-')}:${role}`, sessionId: log.id, events: log.ownEvents(),
        }) + '\n')
      }
    }
    await appendFile(process.env.DSH_SYSTEM_RECORDING!, JSON.stringify({
      name: steps.join('-'), input: { key, value, steps }, output: { steps: snapshots },
    }) + '\n')
  } finally {
    jobDone.resolve({ status: 'killed' })
    reply.resolve('allowed-once')
    gate.resolve()
    await host.close()
  }
}, 30_000)
