// Observe pathname lookup, open-descriptor identity and bytes received over TCP
// after each operation. Start every schedule with a fresh file and connection.
import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtemp, open, readFile, rename, rm, stat, writeFile } from 'node:fs/promises'
import { createConnection, createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { compareInputs } from './compare-predictions.mjs'

function* permutations(remaining) {
  if (!remaining.length) yield []
  for (const [i, event] of remaining.entries()) {
    for (const tail of permutations(remaining.toSpliced(i, 1))) yield [event, ...tail]
  }
}

async function readHeld(file) {
  const data = Buffer.alloc((await file.stat()).size)
  let offset = 0
  while (offset < data.length) {
    const { bytesRead } = await file.read(data, offset, data.length - offset, offset)
    assert.ok(bytesRead > 0)
    offset += bytesRead
  }
  return data
}

async function observe(directory, events) {
  const path = join(directory, 'sample')
  await writeFile(path, Buffer.from([65]))
  const held = await open(path, 'r')
  const server = createServer({ allowHalfOpen: true })
  let client, peer
  try {
    const listening = once(server, 'listening')
    server.listen(0, '127.0.0.1')
    await listening
    const accepted = once(server, 'connection')
    client = createConnection(server.address().port, '127.0.0.1')
    client.on('error', () => {}) // Late write errors are asserted in the write callback.
    const [[remote]] = await Promise.all([accepted, once(client, 'connect')])
    peer = remote
    const chunks = []
    peer.on('data', bytes => chunks.push(bytes))
    peer.setTimeout(5000, () => peer.destroy(new Error('peer made no progress')))
    let captured = null
    const rows = []
    for (const event of events) {
      if (typeof event === 'object' && 'replace' in event) {
        const fresh = join(directory, 'fresh')
        await writeFile(fresh, Buffer.from(event.replace.bytes))
        await rename(fresh, path)
      } else if (typeof event === 'object' && 'overwrite' in event) {
        await writeFile(path, Buffer.from(event.overwrite.bytes))
      } else if (event === 'capture') {
        captured = [...await readFile(path)]
      } else if (event === 'shutdown') {
        const ended = once(peer, 'end')
        client.end()
        await ended
      } else {
        const payload = event === 'sendHeld' ? await readHeld(held) : await readFile(path)
        const goal = Buffer.concat(chunks).length + payload.length
        const error = await new Promise(resolve => client.write(payload, resolve))
        if (peer.readableEnded) {
          assert.ok(['ERR_STREAM_WRITE_AFTER_END', 'EPIPE', 'ERR_STREAM_DESTROYED'].includes(error?.code))
        } else {
          assert.ifError(error)
          while (Buffer.concat(chunks).length < goal) await once(peer, 'data')
        }
      }
      const heldStat = await held.stat()
      const pathStat = await stat(path)
      rows.push({
        held: [...await readHeld(held)],
        path: [...await readFile(path)],
        sameInode: heldStat.dev === pathStat.dev && heldStat.ino === pathStat.ino,
        captured,
        received: [...Buffer.concat(chunks)],
        eof: peer.readableEnded,
      })
    }
    return rows
  } finally {
    client?.destroy()
    peer?.destroy()
    if (server.listening) await new Promise(resolve => server.close(resolve))
    await held.close()
  }
}

const directory = await mkdtemp(join(tmpdir(), 'smh-descriptors-'))
try {
  const events = [{ replace: { bytes: [0, 0xff, 0xc0] } }, { overwrite: { bytes: [0xe6, 0x96, 0xb0, 0] } },
    'capture', 'sendHeld', 'sendPath', 'shutdown']
  await compareInputs(new URL('../../lean/model/.lake/build/bin/model-replay', import.meta.url),
    'descriptors', [...permutations(events)], ops => observe(directory, ops))
} finally {
  await rm(directory, { recursive: true, force: true })
}
