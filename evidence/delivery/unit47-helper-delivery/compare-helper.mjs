// Run one production helper per trace over private pipes. A second real file
// supplies the same logical name on the Host. Disconnect only after stat.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { tmpdir } from 'node:os'
import { fileURLToPath } from 'node:url'
import { Context } from '../../../upstream/vendor/cordis/lib/index.js'
import SshFileSystem from '../../../upstream/packages/ssh/fs-ssh/lib/index.js'
import { apply } from './local-link.mjs'
import { compareInputs } from '../../shared/compare-predictions.mjs'
const digest = bytes => createHash('sha256').update(bytes).digest('hex')
const lib = fileURLToPath(new URL('../../../upstream/packages/ssh/ssh/lib/', import.meta.url))
const inputs = []
const bodies = new Map()
for (const local of ['local-A', 'local-B']) for (const remote of ['', '远程文本', 'other']) {
  for (const bytes of [local, remote]) bodies.set(digest(bytes), bytes)
  for (const online of [true, false]) inputs.push({ localHash: digest(local), sourceHash: digest(remote), online })
}
await compareInputs(new URL('../../../lean/properties/delivery/unit47-helper-delivery/.lake/build/bin/unit47-judge', import.meta.url), '--artifact', inputs, async i => {
  const root = await realpath(await mkdtemp(join(tmpdir(), 'u47-component-')))
  const ctx = new Context()
  try {
    const logical = join(root, 'delivery'), source = join(root, 'source'), audit = join(root, 'audit')
    await writeFile(logical, bodies.get(i.localHash))
    await writeFile(source, bodies.get(i.sourceHash))
    await apply(ctx, { root, lib, logical, source, audit, transport: 'pipe' })
    const fs = new SshFileSystem(ctx)
    const target = await fs.resolve(logical)
    assert.equal((await fs.stat(target)).type, 'file')
    if (!i.online) await writeFile(join(root, 'disconnect'), 'disconnect')
    let bytes = null
    try { bytes = digest(await fs.readBytes(target, undefined, 8192)) }
    catch (e) { if (i.online || e.code !== 'FS_IO_ERROR') throw e }
    const record = JSON.parse(await readFile(audit, 'utf8'))
    assert.equal(record.path, source)
    assert.equal(record.sha, bytes)
    return bytes
  } finally { try { await ctx.fiber.dispose() } finally { await rm(root, { recursive: true, force: true }) } }
})
