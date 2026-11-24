import assert from 'node:assert/strict'
import { mock } from 'node:test'
import { setImmediate as drain } from 'node:timers/promises'
import { apply } from '../../../upstream/packages/llm/llm-retry/src/index.ts'
import { compareTrace } from '../../shared/compare-predictions.mjs'

const binary = new URL('../../../lean/properties/turns/unit18-model-stream-retry/.lake/build/bin/unit18-judge', import.meta.url)
async function exercise({ budget, ops }, check) {
  const events = []
  const outcomes = []
  const tasks = []
  const cleanups = []
  const cancel = new AbortController()
  let recover, projection, state
  let step = 1
  const session = { append(type, data) {
    const event = { type, data }
    state = projection.apply(state, event)
    events.push(event)
  } }
  // Ports capture the real plugin listener and fold its registered projection.
  // The production backoff timer and abort handler run against a controlled clock.
  await apply({
    fiber: { uid: 1 },
    sessionProjections: { async register(p) {
      projection = p; state = p.init()
      return { stateOf: () => state }
    } },
    on(event, listener) { assert.equal(event, 'agent/request-error'); recover = listener; return () => {} },
    effect(setup) { cleanups.push(setup()) },
  })
  mock.timers.enable({ apis: ['setTimeout'] })
  try {
    for (const op of ops) {
      if (op === 'tick') mock.timers.tick(100)
      else if (op === 'stop') cancel.abort()
      else if (op === 'nextStep') session.append('step/start', { turn: 1, step: ++step })
      else {
        const task = recover({ agent: { session }, turn: 1, step, provider: 'local',
          failure: { code: op === 'transport' ? 'TRANSPORT' : 'INVALID_RESPONSE', message: 'fixture' },
          retryPolicy: { mode: 'normal', maxRetries: budget, retryableCodes: ['TRANSPORT'],
            initialDelayMs: 100, maxDelayMs: 100, jitterRatio: 0 }, signal: cancel.signal },
        async () => { outcomes.push('fallback'); return undefined }).then(result => {
          if (result?.kind === 'retry') outcomes.push('retry')
          else if (cancel.signal.aborted) outcomes.push('cancelled')
        })
        tasks.push(task)
      }
      await drain()
      const attempts = type => events.filter(e => e.type === type).map(e => [e.data.step, e.data.retry])
      check(op, { scheduled: attempts('llm/retry'), started: attempts('llm/retry-started'), outcomes: [...outcomes] })
    }
  } finally {
    cancel.abort()
    try { await Promise.all(tasks); for (const close of cleanups) await close() } finally { mock.timers.reset() }
  }
}

const inputs = []
for (const budget of [0, 1, 2, 3]) {
  for (let used = 0; used <= budget; used++) {
    const prefix = Array.from({ length: used }, () => ['transport', 'tick']).flat()
    for (const tail of [['invalid'], ['transport', 'tick'], ['transport', 'stop', 'tick'],
      ['nextStep', 'transport', 'tick'], ['nextStep', 'invalid']]) {
      inputs.push({ budget, ops: [...prefix, ...tail] })
    }
  }
}
for (const input of inputs) await compareTrace(binary, input, check => exercise(input, check), '--retry')
console.log('Unit 18 retry:', inputs.length, 'sequences,', inputs.reduce((n, i) => n + i.ops.length, 0), 'steps matched')
