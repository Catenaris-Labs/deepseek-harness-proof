import assert from 'node:assert/strict'
import { ClientAssistantStream } from '../../../upstream/packages/api/session-controller/src/client/sessions/assistant-stream.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

const chunk = text => ({ type: 'text-delta', index: 0, text })
function observe(ops) {
  const stream = new ClientAssistantStream()
  return ops.map((op, revision) => {
    let response
    if (op.openAt || op === 'switchAway') {
      const n = op.openAt?.next
      const entries = stream.replace([], n === undefined ? undefined : {
        revision, activeAttempt: {
          attemptId: 'a', turn: 1, step: 1, nextIndex: n, startedAfterSeq: 0,
          stream: n ? [{ type: 'text-chunks', time0: 0, index: 0, dt: Array(n - 1).fill(1), texts: Array.from({ length: n }, (_, i) => String(i)) }] : []
        }
      })
      assert.deepEqual(entries.map(e => [e.event.data.attemptId, e.event.data.chunk.text]),
        Array.from({ length: n ?? 0 }, (_, i) => ['a', String(i)]))
      return 'open'
    }
    if (op.fragment) {
      const { ours, index } = op.fragment
      response = stream.acceptFrame({ type: 'chunk', revision, attemptId: ours ? 'a' : 'b', index, time: index, chunk: chunk(String(index)) })
    } else if (op.durable) {
      const ending = op.durable.ending
      const type = ending === 'fail' ? 'assistant/attempt' : 'assistant/message'
      response = stream.acceptDurable({
        type: 'event', event: {
          seq: 1, time: 1, type, ...(ending === 'fail' ? {} : { surfaceOp: 'append' }),
          data: ending === 'fail' ? { turn: 1, step: 1, stream: [] } : {
            turn: 1, step: 1, stream: [], interrupted: ending === 'cancel',
            message: {
              id: 'reply', role: 'assistant', source: { kind: 'model', provider: 'fixture', model: 'fixture' },
              content: [{ type: 'text', text: 'reply' }]
            },
          }
        }
      })
    } else if (op.finish) {
      const { ending, index } = op.finish
      response = stream.acceptFrame({
        type: 'end', revision, attemptId: 'a', index, outcome: {
          kind: 'committed', seq: 1,
          eventType: ending === 'fail' ? 'assistant/attempt' : 'assistant/message'
        }
      })
    } else if (op === 'closeStep') {
      response = stream.acceptDurable({ type: 'event', event: { seq: 2, time: 2, type: 'step/end', data: { turn: 1, step: 1 } } })
    } else throw Error('unhandled input')
    return response?.retireAttemptId === 'a' ? 'retire' : response?.type ?? 'silent'
  })
}
const inputs = []
for (const next of [0, 1, 2]) for (const ending of ['complete', 'fail', 'cancel']) {
  const open = { openAt: { next } }, fragment = (ours, index) => ({ fragment: { ours, index } })
  const good = fragment(true, next), foreign = fragment(false, next)
  const settle = { durable: { ending } }, finish = i => ({ finish: { ending, index: i } })
  for (const prefix of [[open], [open, foreign], [open, fragment(true, next + 1), open]]) {
    inputs.push([...prefix, good, settle, finish(next + 1), 'closeStep'],
      [...prefix, good, settle, finish(next + 2), 'closeStep'],
      [...prefix, good, settle, settle, open],
      [...prefix, good, 'switchAway', foreign, settle, finish(next + 1)])
  }
}
await compareInputs(new URL('../../../lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge', import.meta.url), '--frames', inputs, observe)
