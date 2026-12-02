// Two disposable, independent filesystem scopes. Desktop handoff stops at the
// opener callback here; unit 48 also observes a real Launch Services receiver.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { writeFile, readFile, realpath } from 'node:fs/promises'
import { join, relative } from 'node:path'
import { openWorkspace, signal } from '../../upstream/packages/api/workspace-files/tests/harness.ts'
import { remoteErrorOf } from '../../upstream/packages/typert/protocol/src/index.ts'
import { SessionMediaReferences } from '../../upstream/packages/api/session-controller/src/media-references.ts'
import { registerPresentOpen } from '../../upstream/packages/client/ui-deliverables/src/present-open.ts'
import { compareInputs, judgeBinary, settled } from './compare-predictions.mjs'

const binary = (dir, n) => judgeBinary(n, dir)
const digest = bytes => createHash('sha256').update(bytes).digest('hex')
const a = await openWorkspace('delivery-owner-a-')
try {
  const b = await openWorkspace('delivery-owner-b-')
  try {
    const scopes = { A: a, B: b }
    const sources = [[['A', 'one.txt'], 'α'], [['A', 'two.txt'], 'second'], [['B', 'one.txt'], 'β']]
    for (const [[owner, path], content] of sources) await writeFile(join(scopes[owner].workspace, path), content)
    await compareInputs(binary('file-delivery', 22), '--read', ['A', 'B'].flatMap(owner =>
      ['one.txt', 'two.txt', 'absent.txt'].map(path => ({ owner, path, sources }))), async ({ owner, path }) => {
        const subject = scopes[owner]
        try {
          const raw = await subject.endpoint().readBytes(subject.scope, path, {}, signal())
          return Buffer.from(raw.data).toString()
        } catch (err) {
          if (remoteErrorOf(err)?.code !== 'workspace-file/not-found') throw err
          return null
        }
      })

    const routes = new Map()
    const fs = a.ctx.fs
    const path = join(a.workspace, 'one.txt')
    const installed = []
    const ctx = {
      fs, attachments: { imageLimits: { maxImageBytes: 8192 } },
      connection: { fetch: { register(route) { routes.set(route.path, route.fetch); return () => { } } } },
      effect(install) { installed.push(install()) }
    }
    SessionMediaReferences.apply(ctx)
    const media = routes.get('/api/file')
    const versions = ['', 'α', 'β', 'abc'].map(bytes => ({ version: 'sha256-' + digest(bytes), bytes }))
    await compareInputs(binary('revocation', 25), '--version', versions.flatMap(file =>
      ['', 'arbitrary', ...versions.map(v => v.version)].map(requested => ({ requested, file }))), async ({ requested, file }) => {
        await writeFile(path, file.bytes)
        const url = new URL('http://fixture/api/file')
        url.searchParams.set('path', path)
        url.searchParams.set('v', requested)
        const first = await media(new Request(url))
        const redirects = []
        if (first.status === 302) {
          const destination = new URL(first.headers.get('location'), url)
          assert.equal(destination.searchParams.get('path'), path)
          redirects.push(destination.searchParams.get('v'))
          url.search = destination.search
        }
        const response = first.status === 302 ? await media(new Request(url)) : first
        assert.equal(response.status, 200)
        // The original's version is file metadata (fs-local `dev:ino:size:mtimeNs:ctimeNs`). Its
        // device, inode and times differ per run, so it is observed by its kind and size.
        const shown = v => /^\d+(:\d+){4}$/u.test(v ?? '') ? 'metadata:' + v.split(':')[2] : v
        return [redirects.map(shown), [shown(url.searchParams.get('v')), await response.text()]]
      })
    const handoffs = []
    const root = await realpath(a.workspace)
    // Inputs and observations name files relative to the workspace, which differs per run.
    const files = ['one.txt', 'two.txt']
    let records
    const service = a.endpoint()
    registerPresentOpen({
      ...ctx,
      sessionQuery: { readEvent: async () => ({ target: records }) },
      workspaceFiles: { scopeOf: async () => a.scope, stat: (...args) => service.stat(...args) },
      sessionController: {
        workspaceDesktop: () => ({ available: true }), async openWorkspacePath({ path }) {
          handoffs.push([relative(root, path), digest(await readFile(path))])
        }
      }
    })
    const manifest = await Promise.all(files.map(async name => [name, digest(await readFile(join(root, name)))]))
    const slots = [0, 1, 2]
    await compareInputs(binary('desktop-handoff', 48), '--offers',
      [manifest, [...manifest].reverse(), manifest.slice(1), []].flatMap(files =>
        slots.flatMap(i => slots.map(j => ({ files, slots: [i, j] })))), async ({ files, slots }) => {
          records = { type: 'deliverables/presented', data: { turn: 1, callId: 'present', files: files.map(([name]) => ({ path: join(root, name) })) } }
          const rows = []
          for (const index of slots) {
            handoffs.length = 0
            const req = new Request('http://fixture/api/present.open?sessionId=A&seq=3&index=' + index, { method: 'POST' })
            const response = await routes.get('/api/present.open')(req)
            assert.ok(handoffs.length <= 1)
            rows.push([response.status, handoffs[0] ?? null])
          }
          return rows
        })
    await settled()
    for (const dispose of installed.reverse()) await dispose?.()
  } finally { await b.dispose() }
} finally { await a.dispose() }
