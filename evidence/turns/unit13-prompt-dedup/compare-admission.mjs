import assert from 'node:assert/strict'
import { setImmediate as drain } from 'node:timers/promises'
import { SessionCommandController } from '../../../upstream/packages/api/session-controller/src/commands.ts'
import { ReactLoopInbox, inboxProjectionDefinition as projection } from '../../../upstream/packages/core/agent-loop/src/inbox.ts'
import { compareTrace, words } from '../../shared/compare-predictions.mjs'

const binary = new URL('../../../lean/properties/turns/unit13-prompt-dedup/.lake/build/bin/unit13-judge', import.meta.url)

async function exercise({ sameId, ops }, check) {
  const events = []
  const claimed = []
  let state = projection.init()
  const session = {
    inheritedEventCount: 0,
    get seq() { return events.length },
    snapshotEvents(offset) { return events.slice(offset) },
    append(type, data) {
      const event = { type, data, seq: events.length }
      state = projection.apply(state, event)
      events.push(event)
      return event
    },
  }
  const inbox = new ReactLoopInbox(() => state, session, { emit(type, { message }) {
    if (type === 'agent/inbox/claimed') claimed.push(message.source.rpcId)
  } })
  const agent = { id: 'session', session, followup(message) { inbox.append('next-turn', message) } }
  const waits = new Map()
  const pending = new Map()
  let nextGate
  const ctx = { agents: new Map([[agent.id, agent]]), attachments: { async admitPromptContent(content) {
    if (nextGate) {
      const { slot, gate } = nextGate
      waits.set(slot, gate)
      try { await gate.promise } finally { waits.delete(slot) }
    }
    return content
  } }, fileUploads: {
    resolve() { return undefined },
    bindPrompt() { return { commit() {}, [Symbol.dispose]() {} } },
  } }
  const resolver = { resolveAgent: async () => ({ agent }) }
  const open = () => new SessionCommandController(ctx, resolver, '/fixture')
  let controller = open()
  async function submit(slot, valid = true) {
    const requestId = sameId ? 'a' : slot
    const content = [{ type: 'text', text: 'identical message' }]
    if (!valid) content.push({ type: 'file', receiptId: 'unstaged' })
    try {
      const receipt = await controller.prompt({ sessionId: agent.id, requestId, content, mode: 'queue' },
        { kind: 'user', rpcId: requestId })
      assert.equal(receipt.accepted, true)
      return 'accepted'
    } catch (error) {
      if (error.code !== 'session/attachment-invalid') throw error
      return error.code
    }
  }
  for (const op of ops) {
    const slot = op.endsWith('B') ? 'b' : 'a'
    let result
    if (op.startsWith('begin')) {
      nextGate = { slot, gate: Promise.withResolvers() }
      const receipt = submit(slot)
      pending.set(slot, receipt)
      await drain()
      nextGate = undefined
      result = waits.has(slot) ? 'preparing' : await receipt
    } else if (op.startsWith('finish')) {
      waits.get(slot)?.resolve()
      result = await pending.get(slot)
    } else if (op === 'reopen') {
      controller = open() // empty receipt cache, same event log and inbox
      result = 'reopened'
    } else if (op === 'claim') {
      result = inbox.claim('next-turn', 1)[0]?.source.rpcId ?? 'empty'
    } else if (op === 'removeA') {
      const first = inbox.nextTurn.find(message => message.source.rpcId === 'a')
      result = inbox.remove(first?.id ?? 'absent') ? 'removed' : 'absent'
    } else result = await submit('a', op === 'retryA')
    const inserted = events.flatMap(e => e.data.inserted.map(message => message.source.rpcId))
    const counts = ids => ['a', 'b'].map(k => ids.filter(id => id === k).length)
    check(op, { result, preparing: [...waits.keys()], queue: inbox.nextTurn.map(m => m.source.rpcId),
      insertions: counts(inserted), claims: counts(claimed) })
  }
}

const sequences = []
for (const sameId of [true, false]) {
  for (const first of ['A', 'B']) for (const winner of ['A', 'B']) {
    const other = slot => slot === 'A' ? 'B' : 'A'
    for (const between of [[], ['claim'], ['removeA'], ['reopen'], ['retryA'], ['invalidA']]) {
      sequences.push({ sameId, ops: ['begin' + first, 'begin' + other(first), 'finish' + winner,
        ...between, 'finish' + other(winner), 'claim', 'reopen', 'retryA', 'claim'] })
    }
  }
}
for (const suffix of words(['retryA', 'invalidA', 'claim', 'removeA', 'reopen'], 3)) {
  sequences.push({ sameId: true, ops: ['invalidA', ...suffix] })
}
for (const input of sequences) await compareTrace(binary, input, check => exercise(input, check))
console.log('Unit 13:', sequences.length, 'sequences,', sequences.reduce((n, s) => n + s.ops.length, 0), 'steps matched')
