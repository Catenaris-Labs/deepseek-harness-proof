import { continuationProjectionDefinition as projection } from '../../../upstream/packages/api/session-controller/src/continuation.ts'
import { compareInputs, words } from '../../shared/compare-predictions.mjs'

const eventTypes = { turnStart: 'turn/start', stepStart: 'step/start', assistantMessage: 'assistant/message',
  attempt: 'assistant/attempt', unrelated: 'step/end' }
function wire(event, seq) {
  if (typeof event === 'string') return { type: eventTypes[event], data: {}, seq }
  if (event.message) {
    const { kind, appended, nonempty } = event.message
    return { type: 'user/message', seq, surfaceOp: appended ? 'append' : undefined,
      data: { source: { kind }, content: nonempty ? [{ type: 'text', text: 'x' }] : [] } }
  }
  const phase = event.endTurn.phase
  const reason = phase.failed ? { kind: 'error', error: { code: phase.failed.code } }
    : { kind: phase === 'stopped' ? 'aborted' : 'completed' }
  return { type: 'turn/end', data: { reason }, seq }
}
const messages = ['user', 'retry', 'system'].flatMap(kind => [false, true].flatMap(appended =>
  [false, true].map(nonempty => ({ message: { kind, appended, nonempty } }))))
const endings = ['RATE_LIMIT','SERVER','TIMEOUT','TRANSPORT','EMPTY_RESPONSE','STREAM_CLOSED','UNKNOWN']
  .map(code => ({ failed: { code } })).concat(['stopped','completed']).map(phase => ({ endTurn: { phase } }))
const inputs = []
for (const message of messages) {
  for (const actions of words(['attempt','stepStart','assistantMessage'], 2)) {
    for (const ending of endings) inputs.push(['turnStart', message, ...actions, ending])
  }
}
// Also test when a later turn invalidates a previously eligible ending.
const retryable = ['turnStart', { message: { kind: 'user', appended: true, nonempty: true } }, 'attempt', endings[0]]
inputs.push(...words(['turnStart','unrelated'], 3).map(suffix => [...retryable, ...suffix]))
// End-of-turn always clears the intermediate flags. Check every distinct
// prefix as well, including the state immediately after admission or failure.
const prefixes = new Map()
for (const trace of inputs) {
  for (let end = 0; end <= trace.length; end++) {
    const prefix = trace.slice(0, end)
    prefixes.set(JSON.stringify(prefix), prefix)
  }
}
await compareInputs(new URL('../../../lean/properties/turns/unit42-manual-retry/.lake/build/bin/unit42-judge', import.meta.url), '--journal', [...prefixes.values()],
  events => events.reduce((state, e, seq) => projection.apply(state, wire(e, seq)), projection.init()))
