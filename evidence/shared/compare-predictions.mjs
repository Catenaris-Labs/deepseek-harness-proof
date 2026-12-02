// Compute expectations before invoking the production subject. Batch only the Lean IPC.
//
// Two further modes let smh run the same subjects (`SMH_FLAG` selects the Lean flag):
//   SMH_MODE=probe   serve smh requests on stdin. The script's own loops only register
//                    each input's subject; nothing is compared and the Lean binary is not run.
//   SMH_MODE=record  append `{name, input, output}` for every input of that flag to the
//                    JSON Lines file `SMH_RECORD`. Nothing is compared: smh compares the
//                    recording, so a version whose behaviour differs from the model still records.
//   SMH_MODE=serve   as record, but only for the inputs listed in the JSON Lines file
//                    `SMH_REQUESTS`. For runners such as Vitest that own standard input and
//                    output; `e2e-implementation.py` turns the two files into an smh subject.
// smh inputs and outputs are objects. An operation list travels as `{"ops": [...]}`, a
// trace's checkpoints as `{"steps": [...]}` and any other non-object output as
// `{"value": ...}`. `lean-ops-adapter.py` applies the same wrapping to a Lean entry point.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { appendFileSync, globSync, readFileSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { serveProbe } from './probe-stream.mjs'

const root = fileURLToPath(new URL('../..', import.meta.url))
const mode = process.env.SMH_MODE
const selected = process.env.SMH_FLAG
// Each model follows the original `2e39e70`. Where the fork `254a15c` fixes a bug the model
// has a `fixed` variant for the binary and flag listed here; a run on the fork's checkout
// sets SMH_MODEL_VARIANT, and a direct comparison of a listed flag uses that variant.
const variants = new Set(['unit21-judge --targets', 'unit21-judge --restores', 'unit21-judge --observe',
  'unit31-judge --observe', 'unit33-judge --observe', 'unit34-judge --observe', 'unit34-judge --fork',
  'unit35-judge --windows', 'unit36-judge --observe', 'unit38-judge --observe', 'unit23-judge --decisions',
  'unit25-judge --version', 'unit24-judge --routeSteps', 'unit32-judge --observe', 'unit30-judge --observe'])
const variantOf = (binary, flag) => process.env.SMH_MODEL_VARIANT &&
  variants.has(`${fileURLToPath(binary).split('/').at(-1)} ${flag}`) ? [process.env.SMH_MODEL_VARIANT] : []

/** Lean judge of unit `number`, wherever its topic folder places its package. */
export function judgeBinary(number, name) {
  const [dir] = globSync(`lean/properties/*/unit${number}-${name}`, { cwd: root })
  if (!dir) throw new Error(`no directory for unit ${number}-${name}`)
  return pathToFileURL(`${root}/${dir}/.lake/build/bin/unit${number}-judge`)
}

const canonical = input => Array.isArray(input) ? { ops: input } : input
/** JSON text with object keys sorted, so an input matches whatever key order smh sends. */
const stable = value => JSON.stringify(value, (_key, v) =>
  v !== null && typeof v === 'object' && !Array.isArray(v) ? Object.fromEntries(Object.entries(v).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)) : v)
const requested = mode === 'serve'
  ? new Set(readFileSync(process.env.SMH_REQUESTS, 'utf8').split('\n').filter(Boolean)
    .map(line => stable(canonical(JSON.parse(line)))))
  : undefined
/** The inputs smh asked for in serve mode, for suites that build their cases from them. */
export const requestedInputs = () => mode === 'serve'
  ? readFileSync(process.env.SMH_REQUESTS, 'utf8').split('\n').filter(Boolean).map(line => canonical(JSON.parse(line)))
  : undefined
/** In serve mode, whether smh asked for this input. */
const wanted = (flag, input) => flag === selected && (mode !== 'serve' || requested.has(stable(canonical(input))))

const subjects = new Map()
let serving
// smh reads answers on stdout. Scripts report progress with console.log.
if (mode === 'probe') console.log = (...args) => console.error(...args)

const isObject = value => value !== null && typeof value === 'object' && !Array.isArray(value)
const asObject = value => isObject(value) ? value : { value }

/** Register one input's subject; start serving once the script's loops have registered theirs. */
function register(flag, input, run) {
  if (flag !== selected) return
  subjects.set(JSON.stringify(canonical(input)), run)
  serving ??= new Promise(resolve => setImmediate(resolve)).then(() => serveProbe(async request => {
    const subject = subjects.get(JSON.stringify(request))
    if (subject === undefined) throw new Error('input not produced by this script')
    return subject()
  }))
}

/** Resolves once this script has answered every smh request (at once outside probe mode). */
export function settled() {
  return serving ?? Promise.resolve()
}

/** Record one answer; a thrown subject is recorded by its class name, as a probe reports it. */
async function record(flag, input, answer) {
  const object = canonical(input)
  let result
  try {
    result = { output: await answer() }
  } catch (error) {
    result = { error: error == null ? String(error) : Object(error).constructor.name }
  }
  appendFileSync(process.env.SMH_RECORD, JSON.stringify({ name: JSON.stringify(object), input: object, ...result }) + '\n')
}

export async function compareInputs(binary, flag, inputs, observe) {
  if (mode === 'probe') {
    for (const input of inputs) register(flag, input, async () => asObject(structuredClone(await observe(input))))
    return
  }
  if (mode === 'record' || mode === 'serve') {
    for (const input of inputs) if (wanted(flag, input)) await record(flag, input, async () => asObject(structuredClone(await observe(input))))
    return
  }
  for (let start = 0; start < inputs.length; start += 128) {
    const batch = inputs.slice(start, start + 128)
    const request = batch.map((input, i) => JSON.stringify({ id: start + i, input })).join('\n') + '\n'
    const lines = execFileSync(fileURLToPath(binary), [flag, ...variantOf(binary, flag)], { input: request, encoding: 'utf8' }).trimEnd().split('\n')
    assert.equal(lines.length, batch.length)
    for (const [i, input] of batch.entries()) {
      const row = JSON.parse(lines[i])
      assert.equal(row.id, start + i)
      const actual = structuredClone(await observe(input))
      assert.deepStrictEqual(actual, row.output, JSON.stringify(input))
    }
  }
  console.log(flag, inputs.length, 'inputs matched')
}

export function words(alphabet, depth) {
  let layer = [[]]
  const sequences = [...layer]
  for (let n = 0; n < depth; n++) {
    layer = layer.flatMap(prefix => alphabet.map(symbol => [...prefix, symbol]))
    sequences.push(...layer)
  }
  return sequences
}

// Predict from the input alone. The subject receives only a checkpoint sink,
// so it cannot consult the expected state to decide when to release a barrier.
export async function compareTrace(binary, input, exercise, flag = '--steps') {
  const ops = Array.isArray(input) ? input : input.ops
  const run = async () => {
    const actual = []
    // A subject may keep mutating the objects it reported; keep each checkpoint as observed.
    await exercise((op, observed) => { actual.push(structuredClone(observed)) })
    return { steps: actual }
  }
  if (mode === 'probe') {
    register(flag, input, run)
    return
  }
  if (mode === 'record' || mode === 'serve') {
    if (wanted(flag, input)) await record(flag, input, run)
    return
  }
  const line = execFileSync(fileURLToPath(binary), [flag], {
    input: JSON.stringify({ id: 0, input }) + '\n', encoding: 'utf8',
  })
  const { id, output } = JSON.parse(line)
  assert.equal(id, 0)
  assert.equal(output.length, ops.length)
  let index = 0
  await exercise((op, observed) => {
    const where = `step ${index + 1} (${JSON.stringify(op)}), input ${JSON.stringify(input)}`
    assert.deepStrictEqual(op, ops[index], where)
    assert.deepStrictEqual(observed, output[index], where)
    index++
  })
  assert.equal(index, ops.length, 'subject did not visit every input event')
}
