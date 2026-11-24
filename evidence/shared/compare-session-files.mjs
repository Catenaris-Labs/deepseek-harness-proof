// A bounded workspace read and the production session media route compose at
// request admission. Retain the actual Response until after file replacement.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { openWorkspace, signal } from '../../upstream/packages/api/workspace-files/tests/harness.ts'
import { remoteErrorOf } from '../../upstream/packages/typert/protocol/src/index.ts'
import { SessionMediaReferences } from '../../upstream/packages/api/session-controller/src/media-references.ts'
import { compareInputs } from './compare-predictions.mjs'

async function fixture(prefix, cap) {
  const ws = await openWorkspace(prefix)
  const routes = new Map()
  const installed = []
  SessionMediaReferences.apply({ fs: ws.ctx.fs, attachments: { imageLimits: { maxImageBytes: 8192 } },
    connection: { fetch: { register(r) { routes.set(r.path, r.fetch); return () => routes.delete(r.path) } } },
    effect(install) { installed.push(install()) } })
  const service = ws.endpoint({ maxFileBytes: cap })
  const path = join(ws.workspace, 'sample.bin')
  return {
    replace: bytes => writeFile(path, Buffer.from(bytes)),
    async open(version) {
      try {
        await service.readBytes(ws.scope, 'sample.bin', {}, signal())
      } catch (err) {
        if (remoteErrorOf(err)?.code !== 'workspace-file/too-large') throw err
        return { status: ['tooLarge', null] }
      }
      const url = new URL('http://fixture/api/file')
      url.searchParams.set('path', path)
      url.searchParams.set('v', version)
      const response = await routes.get('/api/file')(new Request(url))
      if (response.status === 302) {
        const to = new URL(response.headers.get('location'), url)
        assert.equal(to.searchParams.get('path'), path)
        return { status: ['redirect', to.searchParams.get('v')] }
      }
      assert.equal(response.status, 200)
      return { status: ['ready', null], response }
    },
    async close() {
      for (const dispose of installed.reverse()) await dispose?.()
      await ws.dispose()
    },
  }
}

const versionOf = bytes => 'sha256-' + createHash('sha256').update(Buffer.from(bytes)).digest('hex')
const inputs = []
// Include the original three payloads, SHA-256 padding boundaries and binary multi-block inputs.
const bodies = [
  ['a', 'β', 'new'].map(s => [...Buffer.from(s)]),
  ...[0, 1, 54, 55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 256].map(n =>
    [0, 1, 2].map(seed => Array.from({ length: n + seed }, (_, i) => (i * 131 + seed * 59) & 255))),
]
for (const [first, second, replacement] of bodies) {
  for (const selected of [true, false]) for (const replaced of [true, false])
    for (const replaceFirst of [true, false]) for (const cap of new Set([1, second.length, replacement.length]))
      for (const version of [versionOf(first), versionOf(second), versionOf(replacement), 'stale'])
        inputs.push({ selected, replaced, replaceFirst, cap, version, first, second, replacement })
}

async function compareCap(cap) {
  const a = await fixture('session-service-A-', cap)
  try {
    const b = await fixture('session-service-B-', cap)
    try {
      const read = async reply => reply.response ? [...new Uint8Array(await reply.response.arrayBuffer())] : null
      await compareInputs(new URL('../../lean/model/.lake/build/bin/model-replay', import.meta.url),
        'file-service', inputs.filter(i => i.cap === cap), async i => {
          await Promise.all([a.replace(i.first), b.replace(i.second)])
          const owner = i.selected ? a : b
          const changed = i.replaced ? a : b
          if (i.replaceFirst) await changed.replace(i.replacement)
          const held = await owner.open(i.version)
          if (!i.replaceFirst) await changed.replace(i.replacement)
          const bytes = await read(held)
          const retry = await owner.open(i.version)
          return [held.status, bytes, retry.status, await read(retry)]
        })
    } finally { await b.close() }
  } finally { await a.close() }
}
for (const cap of new Set(inputs.map(i => i.cap))) await compareCap(cap)
