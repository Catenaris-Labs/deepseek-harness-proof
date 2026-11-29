// Runs inside the upstream Web Host composition. Each case pauses one logical
// operation at a real await point, completes other Host requests while it is
// paused, then releases it. The Lean model replays the same schedule and
// compares the settled queues, admitted user messages and retry receipts.
import { randomUUID } from 'node:crypto'
import { appendFile } from 'node:fs/promises'
import { setImmediate as drain } from 'node:timers/promises'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { SessionId } from '@deepseek-ai/dsh-session'
import { MockAdapter, textResponse } from '../../../packages/core/agent-loop/tests/mock-adapter.ts'
import { launchWebScaffold } from './scaffold.ts'

// Await points between the claim splice and the user/message append
// (agent.ts preStep and prepareRequest), and inside prompt admission.
const windowPoints = ['tools-resolve', 'prompt-assemble', 'pre-step', 'request', 'prepare-call'] as const
type Point = typeof windowPoints[number] | 'admission'
type Op = 'stop' | 'submit' | 'steer' | 'retry' | 'moveTarget' | 'moveOther'
const windowOps: Op[][] = [
  [], ['stop'], ['submit'], ['steer'], ['retry'], ['moveTarget'], ['submit', 'moveOther'],
  ['submit', 'stop'], ['stop', 'submit'], ['retry', 'stop'], ['steer', 'stop'],
]
const admissionOps: Op[][] = [[], ['retry'], ['submit'], ['stop'], ['submit', 'retry']]
const cases: [Point, Op[]][] = [
  ...windowPoints.flatMap(point => windowOps.map(ops => [point, ops] as [Point, Op[]])),
  ...admissionOps.map(ops => ['admission', ops] as [Point, Op[]]),
]
const TARGET = 'AWAIT_TARGET'
const OTHER = 'AWAIT_OTHER'

for (const [point, ops] of cases) it(`${point}: ${ops.join(' → ') || 'none'}`, async () => {
  const host = await launchWebScaffold({ compareReplaySession: false })
  const gate = Promise.withResolvers<void>()
  const paused = Promise.withResolvers<void>()
  let armed = false
  const pause = async () => {
    if (!armed) return
    armed = false
    paused.resolve()
    await gate.promise
  }
  try {
    const ctx = host.ctx
    const id = brandString<SessionId>(`await-${point}-${ops.join('-') || 'none'}`)
    ctx.effect(() => ctx.llm.registerAdapter(['await-probe'],
      new MockAdapter(Array.from({ length: 16 }, () => textResponse('ok')))), 'await probe model')
    const agent = (await ctx.agents.create({ sessionId: id, meta: { cwd: host.workspaceCwd },
      agentOptions: { provider: 'await-probe', model: 'fixture' } })).agent
    // Service methods are wrapped on the shared instances the loop calls.
    const tools = ctx.tools, prompts = ctx.systemPrompt, llm = ctx.llm, attachments = ctx.attachments
    const resolve = tools.resolve.bind(tools)
    const assemble = prompts.assemble.bind(prompts)
    const prepareCall = llm.prepareCall.bind(llm)
    const admit = attachments.admitPromptContent.bind(attachments)
    if (point === 'tools-resolve') tools.resolve = async (...args) => { await pause(); return resolve(...args) }
    if (point === 'prompt-assemble') prompts.assemble = async (...args) => { await pause(); return assemble(...args) }
    if (point === 'prepare-call') llm.prepareCall = async (...args) => { await pause(); return prepareCall(...args) }
    if (point === 'admission') attachments.admitPromptContent = async (...args) => { await pause(); return admit(...args) }
    if (point === 'pre-step') ctx.on('agent/pre-step', async (e, next) => { await pause(); return next() }, { prepend: true })
    if (point === 'request') ctx.on('agent/request', async (e, next) => { await pause(); return next() }, { prepend: true })

    const targetRequest = randomUUID()
    const otherRequest = randomUUID()
    const rpc = async (call: () => unknown) => {
      try {
        await call()
        return 'ok'
      } catch (error: unknown) {
        return (error as { code?: string }).code ?? String(error)
      }
    }
    const prompt = (text: string, requestId: string, mode: 'queue' | 'steer' = 'queue') =>
      rpc(() => ctx.sessionController.prompt({ sessionId: id, requestId, mode, content: [{ type: 'text', text }] },
        new AbortController().signal))
    const pending = () => [...agent.inbox.nextTurn, ...agent.inbox.nextStep]
    const move = (text: string) => rpc(() => {
      const item = pending().find(m => m.content.some(b => b.type === 'text' && b.text === text))
      // A claimed message has left both queues; the Host rejects its old item ID.
      const itemId = item?.id ?? agent.session.ownEvents().flatMap(e => e.type === 'agent/inbox/spliced'
        ? e.data.inserted : []).find(m => m.content.some(b => b.type === 'text' && b.text === text))!.id
      return ctx.sessionController.updateQueue({ sessionId: id, itemId, action: { kind: 'steer' } })
    })

    armed = true
    const first = prompt(TARGET, targetRequest)
    await paused.promise
    const results: string[] = []
    for (const op of ops) {
      if (op === 'stop') results.push(await rpc(() => ctx.sessionController.cancel({ sessionId: id })))
      if (op === 'submit') results.push(await prompt(OTHER, otherRequest))
      if (op === 'steer') results.push(await prompt(OTHER, otherRequest, 'steer'))
      if (op === 'retry') results.push(await prompt(TARGET, targetRequest))
      if (op === 'moveTarget') results.push(await move(TARGET))
      if (op === 'moveOther') results.push(await move(OTHER))
      await drain()
    }
    gate.resolve()
    results.unshift(await first)
    const settle = async () => {
      for (let i = 0; i < 20; i++) {
        await agent.whenIdle()
        await drain()
      }
    }
    await settle()
    const texts = (messages: readonly { content: readonly { type: string }[] }[]) =>
      messages.map(m => m.content.flatMap(b => b.type === 'text' ? [(b as { text: string }).text] : []).join(''))
    const observe = () => {
      const events = agent.session.ownEvents()
      return {
        nextTurn: texts(agent.inbox.nextTurn), nextStep: texts(agent.inbox.nextStep),
        users: texts(events.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'user' ? [e.data] : [])),
        ends: events.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : []),
      }
    }
    const settled = observe()
    const before = JSON.stringify(agent.session.ownEvents().filter(e => e.type === 'agent/inbox/spliced'))
    const retry = await prompt(TARGET, targetRequest)
    await settle()
    const requeued = JSON.stringify(agent.session.ownEvents().filter(e => e.type === 'agent/inbox/spliced')) !== before
    if (process.env.DSH_SESSION_DUMP) {
      await appendFile(process.env.DSH_SESSION_DUMP, JSON.stringify({
        source: `await:${point}:${ops.join('-') || 'none'}`, sessionId: agent.id, events: agent.session.ownEvents(),
      }) + '\n')
    }
    await appendFile(process.env.DSH_AWAIT_RECORDING!, JSON.stringify({
      input: { point, ops }, output: { results, ...settled, retry, requeued },
    }) + '\n')
    expect(paused).toBeDefined()
  } finally {
    gate.resolve()
    await host.close()
  }
}, 30_000)
