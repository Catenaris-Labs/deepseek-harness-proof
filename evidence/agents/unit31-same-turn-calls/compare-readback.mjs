// Compare the outstanding-ID projection in memory; no sessions are written.
import { assertV4LifecycleRelationships } from '../../../upstream/packages/session/session-format-v3-to-v4/src/relationships.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

function words(alphabet, depth) {
  let layer = [[]]
  const all = [...layer]
  for (let i = 0; i < depth; i++) {
    layer = layer.flatMap(xs => alphabet.map(x => [...xs, x]))
    all.push(...layer)
  }
  return all
}

function readable(ids, completions) {
  const events = []
  function add(type, data, surface = false) {
    events.push({ type, seq: events.length, time: 0, data, ...(surface ? { surfaceOp: 'append' } : {}) })
  }
  const at = { turn: 1, step: 1 }
  const call = { name: 'probe', arguments: '{}' }
  add('turn/start', { turn: 1 })
  add('step/start', at)
  add('assistant/message', { ...at, message: { content: ids.map(id => ({ type: 'tool-call', ...call, id })) } }, true)
  for (const callId of ids) add('tool/call', { ...at, ...call, callId })
  for (const toolCallId of completions) add('tool/result', { ...at, message: { toolCallId } }, true)
  add('step/end', at)
  add('turn/end', { turn: 1 })
  try {
    // This validator operates on the relationship fields of already-decoded records.
    assertV4LifecycleRelationships({ events }, new Set(events.map(e => e.type)))
    return true
  } catch (error) {
    if (!/repeats advertised tool call|has no advertised tool lifecycle|leaves unresolved tool call/u.test(error.message)) throw error
    return false
  }
}

const domain = words(['a', 'b', 'c'], 3)
const inputs = domain.flatMap(ids => domain.map(order => ({ ids, order })))
if (process.argv.includes('--record')) {
  for (const { ids, order } of inputs) console.log(JSON.stringify({ input: [ids, order], output: readable(ids, order) }))
} else {
  await compareInputs(new URL('../../../lean/properties/agents/unit31-same-turn-calls/.lake/build/bin/unit31-judge', import.meta.url),
    '--readable', inputs, ({ ids, order }) => readable(ids, order))
}
