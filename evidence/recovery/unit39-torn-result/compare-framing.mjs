import { SessionLogScanner, toHeaderLine } from '../../../upstream/packages/session/session-persistence-jsonl/src/format.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

const header = Buffer.from(JSON.stringify(toHeaderLine({ version: 4, id: 'u39', isSeeded: false, createdAt: 0, delegationDepth: 0 })) + '\n')
const rows = [
  { type:'turn/start', seq:0, time:1, data:{turn:1} },
  { type:'user/message', seq:1, time:2, surfaceOp:'append', data:{id:'u', role:'user',
    source:{kind:'user'}, content:[{type:'text', text:'测😀\nA'}]} },
  { type:'turn/end', seq:2, time:3, data:{turn:1, reason:{kind:'completed'}} },
]
const body = Buffer.from(rows.map(row => JSON.stringify(row) + '\n').join(''))
const inputs = []
for (let eof = 0; eof <= body.length; eof++) {
  for (const width of [1, 7, body.length]) {
    const chunks = []
    for (let start = 0; start < eof; start += width) chunks.push([...body.subarray(start, Math.min(start + width, eof))])
    inputs.push(chunks)
  }
}
await compareInputs(new URL('../../../lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge', import.meta.url), '--framing', inputs,
  chunks => {
    const scanner = new SessionLogScanner(header)
    for (const chunk of chunks) scanner.write(Buffer.from(chunk))
    const seen = scanner.checkpoint().inputBytes - header.length
    const result = scanner.finish()
    return { seen, committed:result.committedBytes - header.length, records:result.events.length }
  })

const physical = []
for (const strict of [true, false]) for (const lines of [
  ['start', 'message', 'turnEnd'], ['start', 'eofFragment'], ['start', 'malformed'],
  ['start', 'malformed', 'message'], ['start', 'malformed', 'message', 'turnEnd'],
]) physical.push({ strict, lines })

await compareInputs(new URL('../../../lean/properties/recovery/unit39-torn-result/.lake/build/bin/unit39-judge', import.meta.url), '--physical', physical, input => {
  const scanner = new SessionLogScanner(header, input.strict ? 'strict' : 'recoverable')
  const results = []
  for (const line of input.lines) {
    const row = { start: rows[0], message: rows[1], turnEnd: rows[2] }[line]
    const bytes = row ? JSON.stringify(row) + '\n' : line === 'malformed' ? '{\n' : '{'
    try {
      scanner.write(Buffer.from(bytes))
    } catch (error) {
      if (!String(error).includes('unparsable committed event')) throw error
      results.push([true, scanner.checkpoint().eventCount])
      return results
    }
    results.push([false, scanner.checkpoint().eventCount])
  }
  const done = scanner.finish()
  if (done.events.length !== results.at(-1)[1]) throw Error('finished journal changed committed prefix')
  return results
})
