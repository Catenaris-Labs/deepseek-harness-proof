// Staged under apps/web/tests by run-review-traces.sh, alongside the real Web fixture.
import { randomUUID } from 'node:crypto'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { expect, it } from 'vitest'
import { setApprovalPolicy } from '@deepseek-ai/dsh-user-approval'
import { LlmError, LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import { defineTool } from '@deepseek-ai/dsh-tools'
import type { SessionId } from '@deepseek-ai/dsh-session'
import { AUTO_REVIEW_FIXTURE } from '../auto-review-fixture.ts'
import { launchWebScaffold, type WebScaffold } from '../scaffold.ts'
import { compareTrace, requestedInputs } from './compare-predictions.mjs'

const plans = {
  10: [
    ['first', 'humanA', 'callB', 'callC'],
    ['first', 'auto', 'humanA', 'callB', 'allowB', 'callC', 'allowC'],
    ['first', 'auto', 'humanA', 'callB', 'denyB', 'humanB', 'callC', 'allowC'],
    ['first', 'auto', 'humanA', 'callB', 'stopB'],
    ['first', 'humanA', 'callB', 'auto', 'callC', 'allowC'],
  ],
  11: [
    ['auto', 'callA', 'unload', 'load', 'auto', 'callC', 'lateA', 'allowC'],
    ['auto', 'callA', 'unload', 'callB', 'load', 'auto', 'callC', 'allowC'],
    ['auto', 'callA', 'allowA', 'unload', 'load', 'callB', 'auto', 'callC', 'allowC'],
    ['auto', 'unload', 'load', 'auto', 'callB', 'unload', 'load', 'auto', 'callC', 'allowC'],
  ],
  12: [
    ['callA', 'remove', 'allowA', 'callB', 'allowB', 'callC', 'allowC'],
    ['callA', 'allowA', 'remove', 'callB', 'allowB', 'callC', 'allowC'],
    ['callA', 'allowA', 'remove', 'callB', 'withdraw'],
    ['callA', 'remove', 'allowA', 'callB', 'withdraw'],
  ],
  16: [
    ['callA', 'timeoutA', 'callB', 'allowB'],
    ['callA', 'providerA', 'callB', 'allowB'],
    ['callA', 'malformedA', 'callB', 'allowB'],
    ['callA', 'protocolA', 'callB', 'allowB'],
    ['callA', 'denyA', 'humanAllowA', 'callB', 'allowB'],
    ['callA', 'denyA', 'humanDenyA', 'callB', 'allowB'],
    ['callA', 'providerA', 'callB', 'denyB', 'humanAllowB'],
    ['never', 'callA', 'denyA', 'callB', 'allowB'],
    ['never', 'callA', 'timeoutA', 'callB', 'allowB'],
  ],
} as const
type Unit = keyof typeof plans
type Op = (typeof plans)[Unit][number][number]
const provider = 'proof-trace'
const model = 'controlled'
const labels = ['A', 'B', 'C'] as const
type Label = typeof labels[number]
const toolId = (slot: Label) => `trace-${slot}` as ToolCallId
const timeout = 12_000
const until = (condition: () => boolean) => expect.poll(condition, { timeout, interval: 15 }).toBe(true)

function* textReply(text: string): Iterable<StreamChunk> {
  yield { type: 'block-start', index: 0, blockType: 'text' }
  yield { type: 'text-delta', index: 0, text }
  yield { type: 'block-end', index: 0, block: { type: 'text', text } }
  yield { type: 'finish', reason: { kind: 'stop' } }
}

// The model supplies a requested tool call or review text. Only the Host
// selects the reviewer, asks a human, resolves tools and records the result.
type ReviewReply = boolean | 'timeoutA' | 'providerA' | 'malformedA' | 'protocolA'

class Provider extends LlmAdapter {
  readonly requests = Array.from({ length: 4 }, () => Promise.withResolvers<{ slot: Label; name: string } | null>())
  readonly reviews = new Map<Label, { answer: PromiseWithResolvers<ReviewReply>; signal?: AbortSignal; returned: PromiseWithResolvers<void> }>()
  private next = 0

  override async listModels(provider: string) { return [{ provider, id: model, name: model }] }
  override async resolveModel(provider: string, id: string) { return { provider, id, name: id, contextWindow: 128_000 } }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    if (options.purpose === 'auto-review') {
      const block = options.messages.at(-1)?.content[0]
      if (block?.type !== 'text') throw new Error('missing pending review action')
      const pending = JSON.parse(block.text)
      expect(pending.kind).toBe('tool-call')
      const { slot } = JSON.parse(pending.arguments)
      expect(labels).toContain(slot)
      expect(this.reviews.has(slot)).toBe(false)
      const answer = Promise.withResolvers<ReviewReply>()
      const returned = Promise.withResolvers<void>()
      this.reviews.set(slot, { answer, signal: options.signal, returned })
      const allow = await answer.promise
      returned.resolve()
      if (allow === 'timeoutA') throw new LlmError('fixture reviewer timeout', 'TIMEOUT')
      if (allow === 'providerA') {
        const text = '{"risk":"low","decision":"allow"}'
        yield { type: 'block-start', index: 0, blockType: 'text' }
        yield { type: 'text-delta', index: 0, text }
        yield { type: 'block-end', index: 0, block: { type: 'text', text } }
        yield { type: 'finish', reason: { kind: 'error', failure: { code: 'SERVER', message: 'fixture provider error' } } }
        return
      }
      if (allow === 'malformedA' || allow === 'protocolA') {
        yield* textReply(allow === 'malformedA' ? '{' : '{"risk":"high","decision":"allow"}')
        return
      }
      yield* textReply(allow ? '{"risk":"low","decision":"allow"}' : '{"risk":"medium","decision":"deny"}')
      return
    }
    const call = await this.requests[this.next++]!.promise
    if (!call) { yield* textReply('done'); return }
    const raw = JSON.stringify({ slot: call.slot })
    const id = toolId(call.slot)
    yield { type: 'block-start', index: 0, blockType: 'tool-call' }
    yield { type: 'tool-call-delta', index: 0, id, name: call.name, argumentsDelta: raw }
    yield { type: 'block-end', index: 0, block: { type: 'tool-call', id, name: call.name, arguments: raw } }
    yield { type: 'finish', reason: { kind: 'tool-calls' } }
  }
  finish() {
    for (const gate of this.requests) gate.resolve(null)
    for (const review of this.reviews.values()) review.answer.resolve(true)
  }
}

async function exercise(unit: Unit, ops: readonly Op[], check: (op: Op, state: object) => void) {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-review-trace-'))
  const adapter = new Provider()
  const humans = new Map<ToolCallId, PromiseWithResolvers<'allowed-once' | 'rejected'>>()
  let host: WebScaffold | undefined
  let restore: (() => Promise<void>) | undefined
  try {
    const overlay = join(fixture, 'model.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    host = await launchWebScaffold({
      ...AUTO_REVIEW_FIXTURE, extraOverlayPath: [AUTO_REVIEW_FIXTURE.extraOverlayPath, overlay],
    })
    const { ctx } = host
    const web = host
    async function rpc(method: string, request: object) {
      const response = await web.hostFetch('/api/' + method, { method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ type: 'client-request', rpcId: randomUUID(), method, payload: { args: { request } } }) })
      const { result } = await response.json()
      expect(result, method).toMatchObject({ ok: true })
      return result.value
    }
    ctx.llm.registerAdapter([provider], adapter)
    const effects: Label[] = []
    const register = (name: string) => ctx.tools.register(defineTool({
      name, description: 'Record the supplied fixture label.', parameters: { slot: { type: 'string', required: true } },
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
      async execute({ slot }) {
        expect(labels).toContain(slot)
        effects.push(slot as Label)
        return slot
      },
    }))
    register('trace_keep')
    const remove = register('trace_remove')
    ctx.on('tools/pre-execute', (exec, next) =>
      unit === 10 && exec.callId === toolId('A') ? { kind: 'ask', reason: 'fixture human approval' } : next())
    ctx.on('approval/request', async (request, next) => {
      if (!request.callId || !labels.some(label => request.callId === toolId(label))) return next()
      const answer = Promise.withResolvers<'allowed-once' | 'rejected'>()
      humans.set(request.callId, answer)
      return await answer.promise
    }, { prepend: true })

    const { sessionId } = await rpc('session/create', { cwd: fixture }) as { sessionId: SessionId }
    const agent = ctx.agents.get(sessionId)!
    const { session } = agent
    const permissions = ctx.permissionPresets
    const tools = ctx.tools
    if (unit === 11) permissions.set(session, 'danger-full-access')
    if (unit === 12 || unit === 16) permissions.set(session, 'auto')
    const plugin = (name: string) => [...ctx.loader.entries()].find(entry => entry.options.id === name)!
    const auto = plugin('auto-review')
    const generations = new Set([auto.fiber])
    const result = (slot: Label) => session.snapshotEvents().find(e => e.type === 'tool/result' && e.data.message.toolCallId === toolId(slot))
    function status(slot: Label) {
      const r = result(slot)
      if (r?.type === 'tool/result') {
        if (!r.data.message.isError) return 'ok'
        const code = r.data.error?.code
        return code === 'UNKNOWN_TOOL' ? 'missing' : code === 'ABORTED_BEFORE_DISPATCH' ? 'cancelled' : String(code)
      }
      const events = session.snapshotEvents()
      const ask = events.find(e => e.type === 'approval/asked' && e.data.callId === toolId(slot))
      if (ask?.type === 'approval/asked' && !events.some(e => e.type === 'approval/decided' && e.data.id === ask.data.id)) return 'human'
      if (adapter.reviews.has(slot)) return 'review'
      return 'idle'
    }
    await rpc('session/prompt', { sessionId, requestId: randomUUID(), mode: 'queue', content: [{ type: 'text', text: 'Run the local probes.' }] })
    let issued = 0
    for (const op of ops) {
      const slot = (op === 'first' ? 'A' : op.at(-1)) as Label
      if (op === 'never') setApprovalPolicy(session, 'never')
      else if (op === 'auto') permissions.set(session, 'auto')
      else if (op === 'first' || op.startsWith('call')) {
        const name = unit === 12 && slot === 'A' ? 'trace_remove' : 'trace_keep'
        adapter.requests[issued++]!.resolve({ slot, name })
        await until(() => status(slot) !== 'idle')
      } else if (op.startsWith('human')) {
        await until(() => humans.has(toolId(slot)))
        humans.get(toolId(slot))!.resolve(op === 'humanDenyA' ? 'rejected' : 'allowed-once')
        await until(() => !!result(slot))
      } else if (op.startsWith('allow') || op === 'denyB' || op === 'denyA') {
        adapter.reviews.get(slot)!.answer.resolve(op.startsWith('allow'))
        await until(() => !!result(slot) || status(slot) === 'human')
      } else if (op === 'timeoutA' || op === 'providerA' || op === 'malformedA' || op === 'protocolA') {
        adapter.reviews.get('A')!.answer.resolve(op)
        await until(() => !!result('A') || status('A') === 'human')
      } else if (op === 'lateA') {
        expect(status('C')).toBe('review')
        const old = adapter.reviews.get('A')!
        expect(old.signal?.aborted).toBe(true)
        await old.returned.promise
        old.answer.resolve(false) // second completion of the first generation's own producer
        await new Promise<void>(resolve => setImmediate(resolve))
      } else if (op === 'stopB') {
        agent.cancel({ kind: 'user' }, { keepInbox: true })
        const pending = adapter.reviews.get('B')!
        await until(() => pending.signal?.aborted === true)
        pending.answer.resolve(true)
        await until(() => !!result('B'))
      } else if (op === 'remove') remove()
      else if (op === 'load') await auto.update({ disabled: false })
      else if (op === 'withdraw' || op === 'unload') {
        const entry = op === 'withdraw' ? plugin('session-projection') : auto
        const held = labels.filter(k => status(k) === 'review')
        let drained = false
        const draining = entry.update({ disabled: true }).then(() => { drained = true })
        void draining.catch(() => {})
        if (op === 'withdraw') restore = async () => { await entry.update({ disabled: false }); await ctx.loader.await() }
        for (const k of held) {
          const pending = adapter.reviews.get(k)!
          await until(() => pending.signal?.aborted === true)
          await new Promise<void>(resolve => setImmediate(resolve))
          expect(drained).toBe(false)
          pending.answer.resolve(true)
        }
        await draining
        for (const k of held) await until(() => !!result(k))
      }
      const state = { preset: permissions.current(session), slots: labels.map(status),
        effects: labels.map(k => effects.filter(effect => effect === k).length) }
      if (unit === 11) {
        if (auto.fiber) generations.add(auto.fiber)
        Object.assign(state, { mounted: permissions.names.includes('auto'), generation: generations.size - 1 })
      } else if (unit === 12) {
        const disposed = session.snapshotEvents().some(e => e.type === 'turn/end' && e.data.reason.kind === 'aborted' && e.data.reason.reason.kind === 'disposed')
        Object.assign(state, { registered: !!tools.get('trace_remove'), projection: !!ctx.get('sessionProjections'), disposed })
      }
      if (unit === 16) {
        const events = session.snapshotEvents()
        const asks = events.filter(e => e.type === 'approval/asked')
        const labelFor = (id: ToolCallId | undefined) => labels.find(k => toolId(k) === id)
        check(op, { policy: ctx.approval.overrideOf(session), reviewed: [...adapter.reviews.keys()],
          slots: state.slots.slice(0, 2), effects: state.effects.slice(0, 2),
          results: events.flatMap(e => e.type === 'tool/result' ? [labelFor(e.data.message.toolCallId)] : []),
          asked: asks.map(e => labelFor(e.data.callId)),
          answers: events.flatMap(e => e.type === 'approval/decided'
            ? [[labelFor(asks.find(a => a.data.id === e.data.id)?.data.callId), e.data.outcome]] : []) })
      } else check(op, state)
    }
    adapter.finish()
    await agent.whenIdle()
  } finally {
    adapter.finish()
    for (const human of humans.values()) human.resolve('allowed-once')
    try { await restore?.() } finally {
      try { await host?.close() } finally { await rm(fixture, { recursive: true, force: true }) }
    }
  }
}

const directories = { 10: 'lean/properties/approval/unit10-auto-review-switch', 11: 'lean/properties/approval/unit11-auto-review-reload', 12: 'lean/properties/gate/unit12-tool-removal', 16: 'lean/properties/approval/unit16-auto-review-failure' }
// DSH_REVIEW_UNITS (comma separated) restricts a run to some units, so each records alone.
const only = process.env.DSH_REVIEW_UNITS?.split(',').map(Number)
for (const unit of [10, 11, 12, 16] as const) {
  if (only && !only.includes(unit)) continue
  const binary = pathToFileURL(join(process.env.DSH_PROOF_ROOT!, directories[unit], '.lake/build/bin', `unit${unit}-judge`))
  // Serving smh, run the operation lists it sent instead of the fixed plans.
  const lists = (requestedInputs()?.map(input => input.ops) ?? plans[unit]) as readonly (readonly Op[])[]
  for (const ops of lists) {
    it(`unit ${unit}: ${ops.join(' → ')}`, () =>
      compareTrace(binary, ops, (check: (op: Op, state: object) => void) => exercise(unit, ops, check)), 60_000)
  }
}
