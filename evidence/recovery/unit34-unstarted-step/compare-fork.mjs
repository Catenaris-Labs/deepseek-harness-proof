// The parent has already completed both calls. Only the selected prefix is
// inherited, so the fork can have a different terminal result from the parent.
import assert from 'node:assert/strict'
import { buildForkSeed } from '../../../upstream/packages/core/session/src/fork.ts'
import { ConversationNodeAssembler } from '../../../upstream/packages/client/ui-conversation/src/client/conversation/assembler.ts'
import { assistantDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/assistant.ts'
import { toolDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/tool.ts'
import { unknownFallbackDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/fallback.ts'
import { chatViewDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/chat-snapshot-builder.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

function observe({ declarations, starts, settled, boundary }) {
  const parent = []
  const add = (seq, type, data, meta = {}) => parent.push({ seq, type, time: seq, data, ...meta })
  add(0, 'turn/start', { turn: 1 })
  for (const [index, d] of declarations.entries()) {
    const s = starts[index], r = settled[index]
    const location = { turn: d.turn, step: d.step }
    add(d.seq - 1, 'step/start', location)
    add(d.seq, 'assistant/message', { ...location, stream: [], message: { id: 'decl-' + d.seq, role: 'assistant',
      source: { kind: 'model', provider: 'fixture', model: 'fixture' },
      content: [{ type: 'tool-call', id: d.id, name: d.name, arguments: d.arg }] } }, { surfaceOp: 'append' })
    add(s.seq, 'tool/call', { ...location, callId: s.id, name: s.name, arguments: s.arg })
    add(r.seq, 'tool/result', { ...location, message: { id: 'result-' + r.seq, role: 'tool', toolCallId: d.id,
      source: { kind: 'tool', callId: d.id }, isError: false, content: r.payload.values.map(text => ({ type: 'text', text })) } },
    { sourceEventSeqs: r.sources, surfaceOp: 'append' })
    add(r.seq + 1, 'step/end', location)
  }
  add(parent.length, 'turn/end', { turn: 1, reason: { kind: 'completed' } })
  const original = structuredClone(parent)
  const child = buildForkSeed(parent, boundary)
  assert.deepEqual(parent, original)
  assert.deepEqual(child.slice(0, boundary + 1), original.slice(0, boundary + 1))
  const marker = child[boundary + 1]
  assert.equal(marker.type, 'session/end-seed')
  assert.equal(marker.data.inherited, true)
  const tail = child.slice(boundary + 2)
  assert.equal(tail.at(-1).data.reason.kind, 'forked')
  const repairs = tail.filter(e => e.type === 'tool/result').map(e => ({
    seq: e.seq, turn: e.data.turn, step: e.data.step, id: e.data.message.toolCallId,
    sources: e.sourceEventSeqs ?? [], code: e.data.error.code,
  }))
  const assembler = new ConversationNodeAssembler(
    { entries: () => [assistantDefinition, toolDefinition], fallbackEntry: () => unknownFallbackDefinition },
    { entries: () => [chatViewDefinition] })
  assembler.replaceWindow(child.map(event => ({ type: 'event', event })), false)
  assembler.activateTarget('chat')
  assembler.flush()
  const view = assembler.snapshot('chat')
  const cards = view.order.flatMap(key => {
    const item = view.nodes.get(key)
    if (item.kind !== 'tool-call' || item.visibility === 'hidden' || item.data.root.kind !== 'tool-result') return []
    const r = item.data.root
    return [[r.callId, r.name, r.call ? [r.call.argsRaw] : [], r.isError ? 'error' : 'ok',
      r.isError ? [] : r.content.map(c => c.text)]]
  })
  return { marker: marker.seq, repairs, cards }
}

const inputs = []
for (const secondId of ['same', 'different']) {
  const declarations = ['same', secondId].map((id, i) => ({
    seq: 2 + 5 * i, turn: 1, step: i + 1, id, name: 'tool-' + i, arg: JSON.stringify({ i }) }))
  const starts = declarations.map(c => ({ ...c, seq: c.seq + 1 }))
  const settled = starts.map(c => ({ seq: c.seq + 1, turn: 1, step: c.step, sources: [c.seq],
    payload: { id: c.id, failed: false, values: ['result-' + c.step] } }))
  for (const boundary of [6, 7, 8, 9]) inputs.push({ declarations, starts, settled, boundary })
}
await compareInputs(new URL('../../../lean/properties/recovery/unit34-unstarted-step/.lake/build/bin/unit34-judge', import.meta.url), '--fork', inputs, observe)
