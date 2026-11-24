// Fixed cap, nonempty chunks no larger than the cap, cursor at any chunk boundary.
import { deepStrictEqual } from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { OutputRing } from '../../../upstream/packages/jobs/jobs-local/src/ring.ts'

const alphabet = ['a', '头', '😀']
const streams = [[]]
let layer = [[]]
for (let length = 1; length <= 3; length++) {
  layer = layer.flatMap(xs => alphabet.map(x => [...xs, x]))
  streams.push(...layer)
}
const binary = fileURLToPath(new URL('../../../lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-judge', import.meta.url))
let checked = 0
for (let cap = 4; cap <= 12; cap++) {
  const requests = []
  const actual = []
  for (const chunks of streams) {
    const ring = new OutputRing()
    const cursors = [0]
    for (const chunk of chunks) {
      ring.append(chunk, undefined, cap)
      cursors.push(cursors.at(-1) + Buffer.byteLength(chunk))
    }
    for (const cursor of cursors) {
      const id = requests.length
      requests.push(JSON.stringify({ id, input: { cap, chunks, cursor } }))
      const read = ring.readFrom(cursor)
      actual.push({ id, output: { earliest: ring.earliest, next: read.next, lossy: read.lossy, texts: read.chunks.map(c => c.text) } })
    }
  }
  const rows = execFileSync(binary, ['--ring'], { input: requests.join('\n') + '\n', encoding: 'utf8' })
  deepStrictEqual(rows.trimEnd().split('\n').map(s => JSON.parse(s)), actual)
  checked += actual.length
}
console.log(`Compared ${checked} chunk-boundary reads with the TypeScript OutputRing`)
