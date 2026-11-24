import assert from 'node:assert/strict'
import { PassThrough } from 'node:stream'
import { setImmediate as drain } from 'node:timers/promises'
import { RemoteStream } from '../../../upstream/packages/api/gateway/src/client/remote-stream.ts'
import { SessionEventStream } from '../../../upstream/packages/api/session-controller/src/client/transport.ts'
import { compareTrace } from '../../shared/compare-predictions.mjs'

const binary = new URL('../../../lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge', import.meta.url)
const connection = { generation: { getSnapshot: () => ({ id: 1, host: { home: '/fixture' } }), subscribe: () => () => {} } }
const record = seq => ({ type: 'event', event: { type: 'turn/start', seq, time: seq, data: { turn: seq + 1 } } })

async function exercise(ops, check) {
  const pipes = new Map()
  const streams = []
  const windows = new Map()
  const repairs = []
  let pending
  let failure
  const remote = {
    $stream: options => new RemoteStream(connection, options),
    session: {
      follow({ address }, signal) {
        const pipe = new PassThrough({ objectMode: true })
        pipes.set(address.sessionId, pipe)
        signal.addEventListener('abort', () => pipe.end(), { once: true })
        pipe.write({ type: 'snapshot', cursor: -1, records: [], hasMore: false, assistantStream: { revision: 0 } })
        return pipe
      },
      page({ address, throughSeq }) {
        assert.equal(address.sessionId, 'a')
        assert.equal(pending, undefined)
        pending = Promise.withResolvers()
        repairs.push(throughSeq)
        return pending.promise
      },
    },
  }
  try {
    for (const id of ['a', 'b']) {
      const stream = new SessionEventStream(remote, { kind: 'session', sessionId: id }, {
        failed: error => { failure = error },
        publish(change) {
          if (change.type === 'replace') windows.set(id, change.entries.map(row => row.event.seq))
          else if (change.type === 'append') windows.get(id).push(change.entry.event.seq)
          else assert.fail(change.type)
        },
      })
      streams.push(stream)
      await stream.open({})
    }
    for (const op of ops) {
      if (op.channel === 'repair') {
        assert.ok(pending)
        pending.resolve({ ok: true, value: { records: Array.from({ length: op.seq + 1 }, (_, seq) => record(seq)), hasMore: false } })
        pending = undefined
      } else pipes.get(op.channel).write(record(op.seq))
      await drain()
      if (failure) throw failure
      if (op.channel === 'b') assert.ok(windows.get('b').includes(op.seq))
      check(op, { entries: windows.get('a'), repairs })
    }
  } finally {
    for (const pipe of pipes.values()) pipe.end()
    await Promise.all(streams.map(stream => stream.dispose()))
  }
}

for (const gap of [2, 3, 5]) for (const foreignFirst of [false, true]) {
  const a = seq => ({ channel: 'a', seq })
  const foreign = { channel: 'b', seq: 0 }
  const plan = [...(foreignFirst ? [foreign, a(0)] : [a(0), foreign]), a(0), a(gap),
    { channel: 'repair', seq: gap }, a(gap), a(1), a(gap + 1)]
  await compareTrace(binary, plan, check => exercise(plan, check), '--journal')
}
console.log('Unit 20: 6 addressed journal sequences, 48 steps matched')
