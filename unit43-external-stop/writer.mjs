import { appendFile, readFile } from 'node:fs/promises'
import { join } from 'node:path'
import { setTimeout } from 'node:timers/promises'
const root = process.argv[2]
const effects = join(root,'effects')
await appendFile(effects, 'before\n')
const deadline = Date.now()+12000
while (true) {
  try { await readFile(join(root,'release')); break }
  catch (error) { if (error.code !== 'ENOENT') throw error }
  if (Date.now() >= deadline) throw new Error('External writer timed out waiting for release')
  await setTimeout(10)
}
await appendFile(effects,'after\n')
