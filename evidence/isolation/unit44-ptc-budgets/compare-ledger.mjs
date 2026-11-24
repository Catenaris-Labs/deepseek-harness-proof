// Differential test for a single text entry in the production combined-output ledger.
import { compareInputs, words } from '../../shared/compare-predictions.mjs'
import { deepStrictEqual } from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { OutputLedger } from '../../../upstream/packages/ptc-runtime/ptc-runtime-node/src/output-ledger.ts'

const binary = fileURLToPath(new URL('../../../lean/properties/isolation/unit44-ptc-budgets/.lake/build/bin/unit44-judge', import.meta.url))
const alphabet = ['a', '\n', '"', '\\', '\u0001', '头', '😀']
const texts = ['', ...alphabet, ...alphabet.flatMap(a => alphabet.map(b => a + b))]
let checked = 0
for (const diagnostic of [null, 'timeout', '期限']) {
  const inputs = []
  const actual = []
  for (let cap = 4; cap <= 32; cap++) {
    for (const text of texts) {
      const id = inputs.length
      inputs.push(JSON.stringify({ id, input: { cap, text, diagnostic } }))
      const ledger = new OutputLedger(cap)
      const sink = []
      ledger.admit({ type: 'text', text }, sink)
      const result = diagnostic === null ? ledger.success(sink) : ledger.failure(sink, { kind: 'timeout', message: diagnostic })
      actual.push({ id, output: result.output.map(entry => entry.text).join('') })
    }
  }
  const raw = execFileSync(binary, ['--ledger'], { input: inputs.join('\n') + '\n', encoding: 'utf8' })
  const expected = raw.trimEnd().split('\n').map(line => JSON.parse(line))
  deepStrictEqual(expected, actual)
  checked += actual.length
}
console.log(`Compared ${checked} single-entry text projections with the TypeScript OutputLedger`)


const batches = [4,8,16,32].flatMap(cap => words(['','A','头','"'],3)
  .flatMap(entries => [null,'timeout'].map(diagnostic => ({cap,entries,diagnostic}))))
await compareInputs(new URL('../../../lean/properties/isolation/unit44-ptc-budgets/.lake/build/bin/unit44-judge',import.meta.url),'--entries',batches,i => {
  const ledger = new OutputLedger(i.cap)
  const sink = []
  const snapshot = (items,truncated) => ({entries:items.map(e => e.text),truncated})
  const frames = i.entries.map(text => {
    ledger.admit({type:'text',text},sink)
    return snapshot(sink,ledger.truncated)
  })
  const end = i.diagnostic === null ? ledger.success(sink) : ledger.failure(sink,{kind:'timeout',message:i.diagnostic})
  return [...frames,snapshot(end.output,Boolean(end.outputTruncated))]
})
