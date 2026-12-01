// Fixed cap, nonempty chunks no larger than the cap, cursor at any chunk boundary.
import { OutputRing } from '../../../upstream/packages/jobs/jobs-local/src/ring.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

const alphabet = ['a', '头', '😀']
const streams = [[]]
let layer = [[]]
for (let length = 1; length <= 3; length++) {
  layer = layer.flatMap(xs => alphabet.map(x => [...xs, x]))
  streams.push(...layer)
}
const inputs = []
for (let cap = 4; cap <= 12; cap++) {
  for (const chunks of streams) {
    let cursor = 0
    const cursors = [0]
    for (const chunk of chunks) cursors.push(cursor += Buffer.byteLength(chunk))
    for (const at of cursors) inputs.push({ cap, chunks, cursor: at })
  }
}
await compareInputs(new URL('../../../lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-judge', import.meta.url),
  '--ring', inputs, ({ cap, chunks, cursor }) => {
    const ring = new OutputRing()
    for (const chunk of chunks) ring.append(chunk, undefined, cap)
    const read = ring.readFrom(cursor)
    return { earliest: ring.earliest, next: read.next, lossy: read.lossy, texts: read.chunks.map(c => c.text) }
  })
