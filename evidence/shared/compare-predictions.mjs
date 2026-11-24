// Compute expectations before invoking the production subject. Batch only the Lean IPC.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { globSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'

const root = fileURLToPath(new URL('../..', import.meta.url))

/** Lean judge of unit `number`, wherever its topic folder places its package. */
export function judgeBinary(number, name) {
  const [dir] = globSync(`lean/properties/*/unit${number}-${name}`, { cwd: root })
  if (!dir) throw new Error(`no directory for unit ${number}-${name}`)
  return pathToFileURL(`${root}/${dir}/.lake/build/bin/unit${number}-judge`)
}

export async function compareInputs(binary, flag, inputs, observe) {
  for (let start = 0; start < inputs.length; start += 128) {
    const batch = inputs.slice(start, start + 128)
    const request = batch.map((input, i) => JSON.stringify({ id: start + i, input })).join('\n') + '\n'
    const lines = execFileSync(fileURLToPath(binary), [flag], { input: request, encoding: 'utf8' }).trimEnd().split('\n')
    assert.equal(lines.length, batch.length)
    for (const [i, input] of batch.entries()) {
      const row = JSON.parse(lines[i])
      assert.equal(row.id, start + i)
      assert.deepStrictEqual(await observe(input), row.output, JSON.stringify(input))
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
  const line = execFileSync(fileURLToPath(binary), [flag], {
    input: JSON.stringify({ id: 0, input }) + '\n', encoding: 'utf8',
  })
  const { id, output } = JSON.parse(line)
  assert.equal(id, 0)
  assert.equal(output.length, ops.length)
  let index = 0
  await exercise((op, actual) => {
    const where = `step ${index + 1} (${JSON.stringify(op)}), input ${JSON.stringify(input)}`
    assert.deepStrictEqual(op, ops[index], where)
    assert.deepStrictEqual(actual, output[index], where)
    index++
  })
  assert.equal(index, ops.length, 'subject did not visit every input event')
}
