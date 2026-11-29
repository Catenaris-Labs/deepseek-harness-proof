// Loaded only in the disposable writer Host. Observe the actual write calls, independently
// of the Web event history. SQLite's one-event frames expose a crash point inside a transaction.
import fs from 'node:fs/promises'
import { appendFileSync } from 'node:fs'
import { syncBuiltinESMExports } from 'node:module'
import { DatabaseSync, StatementSync } from 'node:sqlite'
import { join } from 'node:path'

const witness = join(process.cwd(), 'writes.ndjson')
const observe = row => appendFileSync(witness, JSON.stringify(row) + '\n')
if (process.env.DSH_TEST_BACKEND === 'jsonl') {
  const open = fs.open
  fs.open = async function (path, flags, ...args) {
    const handle = await open(path, flags, ...args)
    if (flags !== 'a' || typeof path !== 'string' || !(/\.jsonl(?:\.zstd)?$/u.test(path))) return handle
    const write = handle.writeFile.bind(handle)
    handle.writeFile = async (content, ...options) => {
      await write(content, ...options)
      observe(path.endsWith('.zstd') ? { path, frame: Buffer.from(content).toString('base64') } : { path, content: content.toString() })
    }
    return handle
  }
  syncBuiltinESMExports()
} else {
  let moving = false
  const run = StatementSync.prototype.run
  StatementSync.prototype.run = function (...args) {
    const payload = args.at(-1)
    if (!this.sourceSQL.startsWith('INSERT INTO frames ') || !(payload instanceof Uint8Array)) return run.apply(this, args)
    const row = JSON.parse(Buffer.from(payload).toString())
    const removal = row.type === 'agent/inbox/moved' || (row.type === 'agent/inbox/spliced' && row.data.outcome === 'canceled')
    if (removal && process.env.DSH_TEST_SQL_CUT === 'sqlite-before') {
      observe({ op: 'before-remove', seq: row.seq })
      process.kill(process.pid, 'SIGKILL')
    }
    const result = run.apply(this, args)
    if (removal) {
      moving = true
      observe({ op: 'remove', seq: row.seq })
      if (process.env.DSH_TEST_SQL_CUT === 'sqlite-middle') process.kill(process.pid, 'SIGKILL')
    } else if (moving) observe({ op: 'insert', seq: row.seq, type: row.type, target: row.data.target })
    return result
  }
  const exec = DatabaseSync.prototype.exec
  DatabaseSync.prototype.exec = function (sql) {
    const result = exec.call(this, sql)
    if (moving && sql === 'COMMIT') {
      moving = false
      observe({ op: 'commit' })
    }
    return result
  }
}
