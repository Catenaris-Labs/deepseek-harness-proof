import { writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { openWorkspace, signal } from '../../../upstream/packages/api/workspace-files/tests/harness.ts'
import { compareInputs, settled, words } from '../../shared/compare-predictions.mjs'
import { remoteErrorOf } from '../../../upstream/packages/typert/protocol/src/index.ts'

// Fixtures stay open until every comparison, or every smh request in probe mode, is answered.
const opened = []
try {
  for (const cap of [1, 2, 3, 4]) {
    const files = await openWorkspace('dsh-unit45-diff-')
    opened.push(files)
    const service = files.endpoint({ maxFileBytes: cap })
    const inputs = words([0, 127, 255], 4).map(bytes => ({ cap, bytes }))
    await compareInputs(new URL('../../../lean/properties/delivery/unit45-large-delivery/.lake/build/bin/unit45-judge', import.meta.url), '--file', inputs,
      async ({ bytes }) => {
        await writeFile(join(files.workspace, 'sample.bin'), Buffer.from(bytes))
        try {
          const result = await service.readBytes(files.scope, 'sample.bin', {}, signal())
          return Array.from(new Uint8Array(result.data))
        } catch (err) {
          if (remoteErrorOf(err)?.code !== 'workspace-file/too-large') throw err
          return null
        }
      })
  }
  await settled()
} finally {
  for (const files of opened) await files.dispose()
}
