// Use the log closer itself, including its real synthetic source edges and
// event ordering. All sequences and crash cuts originate in this driver.
import assert from 'node:assert/strict'
import { ReactLoopInbox, inboxProjectionDefinition as inboxProjection } from '../upstream/packages/core/agent-loop/src/inbox.ts'
import { openTurnClosers } from '../upstream/packages/core/session/src/repair.ts'
import { compareInputs } from './compare-predictions.mjs'

function unit(name, number) {
  return new URL(`../unit${number}-${name}/lean/.lake/build/bin/unit${number}-judge`, import.meta.url)
}
const cause = { kind: 'interrupted' }
const turn = { type: 'turn/start', seq: 0, time: 0, data: { turn: 1 } }
function close(rows) {
  const appended = openTurnClosers(rows, cause)
  assert.equal(appended.at(-1)?.type, 'turn/end')
  assert.equal(appended.at(-1)?.data.reason.kind, 'interrupted')
  const allowed = new Set(['tool/result', 'approval/decided', 'agent/inbox/spliced', 'step/end', 'turn/end'])
  for (const [i, event] of appended.entries()) {
    assert.ok(allowed.has(event.type), 'unexpected recovery action: ' + event.type)
    assert.equal(event.seq, rows.at(-1).seq + i + 1)
  }
  assert.deepStrictEqual(openTurnClosers([...rows, ...appended], cause), [])
  // Crashing again during repair must produce the same remaining records.
  for (let cut = 1; cut < appended.length; cut++) {
    assert.deepStrictEqual(openTurnClosers([...rows, ...appended.slice(0, cut)], cause), appended.slice(cut))
  }
  return appended
}
const message = {
  id: 'message-A', role: 'user', content: [{ type: 'text', text: 'hello' }],
  source: { kind: 'user', rpcId: 'rpc-A' }
}
function prefixes(traces) {
  return [...new Map(traces.flatMap(ops => Array.from({ length: ops.length + 1 }, (_, i) => {
    const prefix = ops.slice(0, i)
    return [JSON.stringify(prefix), prefix]
  }))).values()]
}
await compareInputs(unit('host-crash-recovery', 21), '--restores',
  prefixes([['insert', 'claim', 'admit', 'closeStep'], ['insert', 'remove'], ['insert', 'claim', 'closeStep']]), ops => {
    const events = ops.map((op, i) => {
      const splice = { target: 'next-turn', start: 0, inserted: op === 'insert' ? [message] : [], removedCount: op === 'insert' ? 0 : 1 }
      if (op === 'remove') splice.outcome = 'cancelled'
      const [type, data] = op === 'closeStep' ? ['step/end', { turn: 1, step: 1 }] : op === 'admit'
        ? ['user/message', message] : ['agent/inbox/spliced', splice]
      return { seq: i + 2, time: 0, type, data }
    })
    return close([turn, { seq: 1, type: 'step/start', time: 0, data: { turn: 1, step: 1 } }, ...events])
      .filter(e => e.type === 'agent/inbox/spliced').flatMap(e => e.data.inserted.map(m => [m.source.rpcId, m.id]))
  })
const approvalRuns = []
for (const [a, b] of [['p', 'q'], ['q', 'p']]) {
  for (const allow of [true, false]) {
    const ask = id => ({ id, answer: null }), answer = id => ({ id, answer: allow })
    approvalRuns.push([ask(a), ask(b), answer(a), answer(b)], [ask(a), answer(a), ask(b)], [ask(a), ask(b), answer(b)])
  }
}
await compareInputs(unit('approval-host-crash', 23), '--decisions', prefixes(approvalRuns), ops =>
  close([turn, ...ops.map(({ id, answer }, i) => ({
    seq: i + 1, time: 0, type: answer === null ? 'approval/asked' : 'approval/decided',
    data: answer === null ? { id } : { id, outcome: answer ? 'allowed-once' : 'rejected' }
  }))])
    .filter(e => e.type === 'approval/decided').map(e => [e.data.id, e.data.outcome]))
const cuts = []
for (const id of ['a', 'b']) for (const firstStarted of [true, false]) for (const other of ['a', 'c']) {
  for (const started of [true, false]) for (const done of [true, false]) {
    if (done && !started) continue
    const call = (seq, step, id) => ({ seq, turn: 1, step, id, name: 'probe', arg: JSON.stringify({ step }) })
    const a = call(2, 1, id), b = call(8, 2, other)
    const startA = { ...a, seq: 3 }, startB = { ...b, seq: 9 }
    const result = (c, seq) => ({ seq, turn: 1, step: c.step, sources: [c.seq], payload: { id: c.id, values: ['value'], failed: false } })
    // A finished step is followed by an open step. An earlier result with the
    // same ID is intentionally present in the model and the production log.
    if (firstStarted) cuts.push({
      declarations: [a, b], starts: [startA, ...(started ? [startB] : [])],
      settled: [result(startA, 4), ...(done ? [result(startB, 10)] : [])], next: done ? 11 : started ? 10 : 9
    })
    else cuts.push({ declarations: [a], starts: [], settled: [], next: 3 })
  }
}
await compareInputs(unit('unstarted-step', 34), '--repair', [...new Map(cuts.map(i => [JSON.stringify(i), i])).values()], cut => {
  const entries = [turn, { type: 'step/start', seq: 1, data: { turn: 1, step: 1 } }]
  if (cut.declarations.length > 1) entries.push({ type: 'step/end', seq: 5, data: { turn: 1, step: 1 } },
    { type: 'step/start', seq: 7, data: { turn: 1, step: 2 } })
  for (const d of cut.declarations) entries.push({
    type: 'assistant/message', seq: d.seq, data: {
      turn: d.turn, step: d.step, message: { content: [{ type: 'tool-call', id: d.id, name: d.name, arguments: d.arg }] }
    }
  })
  for (const c of cut.starts) entries.push({ type: 'tool/call', seq: c.seq, data: { turn: c.turn, step: c.step, callId: c.id } })
  for (const r of cut.settled) entries.push({
    type: 'tool/result', seq: r.seq, surfaceOp: 'append', data: {
      turn: r.turn, step: r.step, message: { source: { callId: r.payload.id } }
    }
  })
  return close(entries.sort((a, b) => a.seq - b.seq).map(row => ({ ...row, time: 0 }))).filter(e => e.type === 'tool/result')
    .map(e => ({
      seq: e.seq, id: e.data.message.toolCallId, turn: e.data.turn, step: e.data.step,
      sources: e.sourceEventSeqs ?? [], code: e.data.error.code
    }))
})

// Preserve the queue on the repair event itself and feed it through the
// production consumer. Comparing just the restored message IDs loses this distinction.
const schedules = []
for (const admittedStep of [false, true]) for (const admittedTurn of [false, true]) {
  for (const boundaries of [[false, true, true], [true, false, true]]) schedules.push({admittedStep, admittedTurn, boundaries})
}
// Retain the eight original schedules, then include multiple claimed steers
// and unclaimed ordinary messages. Recovery must preserve their order.
for (const admittedStep of [false, true]) for (const admittedTurn of [false, true]) {
  for (const boundaries of [[], [false, false], [true, false, true, true, true]]) {
    schedules.push({ admittedStep, admittedTurn, extraSteps: 2, extraTurns: 2, observeRemaining: true, boundaries })
  }
}
await compareInputs(unit('host-crash-recovery', 21), '--targets', schedules, input => {
  let state = inboxProjection.init()
  const events = []
  const session = { append(type, data) {
    const event = { seq: events.length, time: 0, type, data }
    events.push(event)
    state = inboxProjection.apply(state, event)
    return event
  } }
  session.append('turn/start', {turn:1})
  session.append('step/start', {turn:1,step:1})
  const inbox = new ReactLoopInbox(() => state, session, { emit() {} })
  const createMessage = tag => ({ ...message, id: 'message-' + tag, source: { kind: 'user', rpcId: 'rpc-' + tag } })
  const steered = createMessage('s')
  const ordinary = createMessage('t')
  inbox.append('next-step', steered)
  inbox.append('next-turn', ordinary)
  for (let i = 0; i < (input.extraSteps ?? 0); i++) inbox.append('next-step', createMessage('s' + i))
  for (let i = 0; i < (input.extraTurns ?? 0); i++) inbox.append('next-turn', createMessage('t' + i))
  inbox.claim('next-turn', 1)
  if (input.admittedStep) session.append('user/message', steered)
  if (input.admittedTurn) session.append('user/message', ordinary)
  for (const e of close(events)) session.append(e.type, e.data)
  const ids = rows => rows.map(m => [m.source.rpcId, m.id])
  const frames = [ids(inbox.nextStep), ids(inbox.nextTurn)]
  for (const atTurn of input.boundaries) frames.push(ids(inbox.claim(atTurn ? 'next-turn' : 'next-step', 2)))
  if (input.observeRemaining) frames.push(ids(inbox.nextStep), ids(inbox.nextTurn))
  return frames
})
