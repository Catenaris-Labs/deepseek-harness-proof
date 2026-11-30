import { createInterface } from 'node:readline'

/** Read one smh case at a time. Complete its write before starting the next case. */
export async function serveProbe(run, { record = false } = {}) {
  for await (const line of createInterface({ input: process.stdin, crlfDelay: Infinity })) {
    if (!line.trim()) continue
    const { id, input } = JSON.parse(line)
    let answer
    try {
      const output = await run(input)
      answer = record ? output : { id, output }
    } catch (error) {
      const kind = error == null ? String(error) : Object(error).constructor.name
      answer = { id, error: kind }
    }
    await new Promise((resolve, reject) => {
      process.stdout.write(JSON.stringify(answer) + '\n', error => error ? reject(error) : resolve())
    })
  }
}
