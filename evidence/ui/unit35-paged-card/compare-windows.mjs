// One session, one finalized declaration and one result per occurrence. Pages
// are actual assembler inputs; keep the same assembler alive across prepends.
import { ConversationNodeAssembler } from '../../../upstream/packages/client/ui-conversation/src/client/conversation/assembler.ts'
import { assistantDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/assistant.ts'
import { toolDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/tool.ts'
import { unknownFallbackDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/fallback.ts'
import { chatViewDefinition } from '../../../upstream/packages/client/ui-chat/src/client/conversation-nodes/chat-snapshot-builder.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

function toEntry(e) {
  const c = e.declare?.call ?? e.start?.call
  const r = e.finish?.result
  const { seq, turn, step } = c ?? r
  let type, data
  if (e.declare) {
    type = 'assistant/message'
    data = { turn, step, stream: [], message: { id: 'm-' + seq, role: 'assistant',
      source: { kind: 'model', provider: 'fixture', model: 'fixture' },
      content: [{ type: 'tool-call', id: c.id, name: c.name, arguments: c.arg }] } }
  } else if (e.start) {
    type = 'tool/call'
    data = { turn, step, name: c.name, arguments: c.arg, callId: c.id }
  } else {
    type = 'tool/result'
    const { id, failed, values } = r.payload
    data = { turn, step, message: { id: 'r-' + seq, role: 'tool', toolCallId: id, source: { kind: 'tool', callId: id },
      content: values.map(text => ({ type: 'text', text })), isError: failed },
      ...(e.finish.recovery ? { error: { name: 'RecoveryError', code: e.finish.recovery } } : {}) }
  }
  return { type: 'event', event: { seq, time: seq, type, data,
    ...(e.start ? {} : { surfaceOp: 'append' }), ...(r?.sources.length ? { sourceEventSeqs: r.sources } : {}) } }
}

function observe(pages) {
  const value = new ConversationNodeAssembler(
    { entries: () => [assistantDefinition, toolDefinition], fallbackEntry: () => unknownFallbackDefinition },
    { entries: () => [chatViewDefinition] })
  return pages.map((page, i) => {
    const entries = page.map(toEntry)
    const more = i + 1 < pages.length
    if (i === 0) {
      value.replaceWindow(entries, more)
      value.activateTarget('chat')
    } else value.prepend(entries, more)
    value.flush()
    const view = value.snapshot('chat')
    return view.order.flatMap(key => {
      const item = view.nodes.get(key)
      if (item.kind !== 'tool-call' || item.visibility === 'hidden' || item.data.root.kind !== 'tool-result') return []
      const r = item.data.root
      return [{ turn: item.location.turn.turn, name: r.name, state: r.isError ? 'error' : 'ok', id: r.callId,
        args: r.call ? [r.call.argsRaw] : [], values: r.content.map(part => part.text) }]
    })
  })
}

function occurrence(seq, turn, step, id, label, started, recovery) {
  const call = { seq, turn, step, id, name: 'probe-' + label, arg: JSON.stringify({ label }) }
  return [{ declare: { call } },
    ...(started ? [{ start: { call: { ...call, seq: seq + 1 } } }] : []),
    { finish: { recovery, result: { seq: seq + 2, turn, step, sources: started ? [seq + 1] : [],
      payload: { id, failed: recovery !== null, values: ['value-' + label] } } } }]
}

// Enumerate equality patterns, turn boundaries and result status independently.
function recordCardPrefixes() {
  for (const ids of ['aa', 'ab', 'aaa', 'aab', 'aba', 'abb', 'abc']) {
    for (let turns = 0; turns < 1 << (ids.length - 1); turns++) {
      for (let failures = 0; failures < 1 << ids.length; failures++) {
        const log = [], steps = [], frames = []
        let turn = 1, step = 0
        for (const [i, id] of [...ids].entries()) {
          if (i > 0 && (turns & (1 << (i - 1)))) { turn++; step = 0 }
          const entries = occurrence(1 + 3*i, turn, ++step, id, 'call-' + i, true, null)
          const payload = entries.at(-1).finish.result.payload
          payload.failed = Boolean(failures & (1 << i))
          log.push(...entries)
          steps.push({key: {turn, step, callId: id}, failed: payload.failed, values: payload.values})
          frames.push(observe([log])[0].map(({turn, id, state, values}) => ({turn, id, state, values})))
        }
        console.log(JSON.stringify({input: {steps}, output: {steps: frames}}))
      }
    }
  }
}

// Compare the production closer and the production UI on the same journal prefix.
async function recordColdHeaders() {
  const { journalInbox } = await import('../../shared/record-inbox-recovery.mjs')
  const { openTurnClosers } = await import('../../../upstream/packages/core/session/src/repair.ts')
  // Started or not, four argument texts, and one to three cold restarts.
  const labels = [['first', { label: 'first' }], ['fresh', { label: 'fresh' }], ['empty', {}],
    ['nested', { label: 'nested', path: ['a', 'é'], n: 1 }]]
  for (const started of [false, true]) for (const [label, args] of labels) for (const restarts of [1, 2, 3]) {
    const { session, events } = journalInbox()
    const name = 'probe-' + label
    const arg = JSON.stringify(args)
    const steps = ['declare', ...(started ? ['start'] : []), ...Array(restarts).fill('restart')]
    const calls = []
    const frames = []
    for (const op of steps) {
      if (op === 'declare' || op === 'start') {
        const call = { seq: session.seq, turn: 1, step: 1, id: 'c', name, arg }
        const event = { [op]: { call } }
        const { type, data } = toEntry(event).event
        session.append(type, data)
        calls.push(event)
      } else {
        for (const e of openTurnClosers(events, { kind: 'interrupted' })) {
          session.append(e.type, e.data)
          if (e.type === 'tool/result') {
            const m = e.data.message
            calls.push({ finish: { recovery: e.data.error.code,
              result: { seq: e.seq, turn: e.data.turn, step: e.data.step, sources: e.sourceEventSeqs ?? [],
                payload: { id: m.toolCallId, failed: m.isError, values: m.content.map(c => c.text) } } } })
          }
        }
      }
      const [rows] = observe([calls])
      if (rows.length > 1) throw new Error('One occurrence produced multiple cards')
      const result = calls.find(e => e.finish)
      frames.push(rows.length ? { name: rows[0].name, args: rows[0].args, errorCode: result.finish.recovery } : null)
    }
    console.log(JSON.stringify({ input: { name, arg, steps }, output: { steps: frames } }))
  }
}

const inputs = []
for (const crossTurn of [false, true]) {
  for (const reuse of [false, true]) {
    const first = occurrence(1, 1, 1, 'a', 'first', true, null)
    // In the declaration-only unknown control the durable start is outside
    // the browser input. The result may still name its durable source.
    for (const [started, code] of [[true, null], [false, null], [true, 'TOOL_OUTCOME_UNKNOWN'],
      [false, 'TOOL_OUTCOME_UNKNOWN'], [false, 'TOOL_NOT_STARTED']]) {
      const second = occurrence(4, crossTurn ? 2 : 1, crossTurn ? 1 : 2,
        reuse ? 'a' : 'b', 'second', started, code)
      if (!started && code !== 'TOOL_NOT_STARTED') second.at(-1).finish.result.sources = [5]
      const all = [...first, ...second]
      inputs.push([all])
      // Cover every possible two-page cut, plus the three-stage declaration-only window.
      for (let cut = 1; cut < all.length; cut++) inputs.push([all.slice(cut), all.slice(0, cut)])
      inputs.push([second.slice(-1), second.slice(0, -1), first])
      // Out-of-window evidence control: only the other occurrence is supplied,
      // so a shared call ID must not transfer its head onto this result.
      inputs.push([second.slice(-1), first])
    }
  }
}
// Hold occurrence identity fixed and vary the two candidate sources independently.
for (const code of [null, 'TOOL_OUTCOME_UNKNOWN']) {
  for (const field of ['name', 'arg', 'both']) {
    const prior = occurrence(1, 1, 1, 'a', 'first', true, null)
    const [decl, start, result] = occurrence(4, 1, 2, 'a', 'second', true, code)
    if (field !== 'arg') start.start.call.name = 'actual-start'
    if (field !== 'name') start.start.call.arg = '{"label":"actual-start"}'
    inputs.push([[...prior, decl, start, result]], [[result], [start], [decl], prior],
      [[result], [decl], prior], [[start, result], [...prior, decl]])
  }
}
if (process.argv.includes('--headers')) await recordColdHeaders()
else if (process.argv.includes('--record')) recordCardPrefixes()
else if (process.argv.includes('--windows-record')) {
  // An exception is an observation too: earlier revisions may reject a window the fixed one renders.
  for (const pages of inputs) {
    let output
    // The message names internal context keys, which are not part of the rendered transcript.
    try { output = observe(pages) } catch { output = { rejected: true } }
    console.log(JSON.stringify({ input: { pages }, output }))
  }
}
else await compareInputs(new URL('../../../lean/properties/ui/unit35-paged-card/.lake/build/bin/unit35-judge', import.meta.url), '--windows', inputs, observe)
