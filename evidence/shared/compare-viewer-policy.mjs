// Ask the Host policy service for its decisions without issuing any remote request.
import { createHash } from 'node:crypto'
import { writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { openWorkspace } from '../../upstream/packages/api/workspace-files/tests/harness.ts'
import { SessionMediaReferences } from '../../upstream/packages/api/session-controller/src/media-references.ts'
import { Context } from '../../upstream/vendor/cordis/lib/index.js'
import { HostConnectionService } from '../../upstream/packages/client/connection/src/rpc-host.ts'
import RemoteAccess from '../../upstream/packages/api/remote-access/src/index.ts'
import { createViewerAccessPolicy } from '../../upstream/packages/experimental/liveshare/src/host/viewer-access-policy.ts'
import { shareViewerPrincipal } from '../../upstream/packages/experimental/liveshare/src/host/viewer-principal.ts'
import { compareInputs, settled, words } from './compare-predictions.mjs'

const ctx = new Context()
const files = await openWorkspace('unit24-media-')
try {
  const access = new RemoteAccess(ctx)
  const actor = { providerId: 'fixture', tenantId: 'test', subjectId: 'reader' }
  const viewer = shareViewerPrincipal('share', actor)
  const owner = { kind: 'owner' }
  let shared = true
  access.registerPolicy('share-viewer', createViewerAccessPolicy({
    share: () => shared ? {
      shareId: 'share', sessionIds: ['session'], sessionMode: 'view', allowsFork: false,
      viewerAdmitted: true, stopped: false
    } : undefined,
    viewerAdmitted: () => true, sourceConfined: () => false,
    forks: { listForShare: () => [] }, workspaces: () => [], offeredPlugins: () => [],
  }))
  const allowed = (principal, action, resource = { kind: 'session', id: 'session' }) => {
    const response = access.decide({ principal, action, resources: [resource] })
    if (response.reason === 'policy-failed') throw Error('viewer policy could not evaluate ' + action)
    return response.kind === 'allow'
  }
  const inputs = [true, false].flatMap(owner => [true, false].map(shared => ({ owner, shared })))
  await compareInputs(new URL('../../lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge', import.meta.url),
    '--policy', inputs, i => {
      shared = i.shared
      const who = i.owner ? owner : viewer
      return {
        timeline: allowed(who, 'session/events'), answer: allowed(who, '$events/result', { kind: 'global' }),
        files: ['stat', 'read', 'readBytes'].map(method => allowed(who, 'workspaceFiles/' + method))
      }
    })
  const connection = new HostConnectionService(ctx, [])
  const peers = { owner:connection.browserPeer, viewer:connection.createPeer({principal:viewer}) }
  let visits = 0
  const path = join(files.workspace,'sample.txt')
  await writeFile(path,'sample')
  const url = new URL('http://fixture.invalid/api/file')
  url.searchParams.set('path',path)
  url.searchParams.set('v','sha256-' + createHash('sha256').update('sample').digest('hex'))
  // Count invocations *inside* the genuine Fetch gate while retaining the real
  // media handler, filesystem, headers, and body.
  SessionMediaReferences.apply({
    fs:files.ctx.fs, attachments:{imageLimits:{maxImageBytes:8192}},
    effect:install => ctx.effect(install),
    connection:{fetch:{register(contribution) {
      return connection.fetch.register({...contribution,fetch(request) {
        visits++
        return contribution.fetch(request)
      }})
    }}},
  })
  const route = connection.createSharedFetchHandler('/api')
  const operations = ['share','unshare','inspectOwner','inspectViewer']
  await compareInputs(new URL('../../lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge', import.meta.url),
    '--routeSteps',words(operations,3),async ops => {
      shared = false
      visits = 0
      const rows = []
      for (const op of ops) {
        if (op === 'share') shared = true
        if (op === 'unshare') shared = false
        const p = op === 'inspectOwner' ? peers.owner : peers.viewer
        const status = []
        const fileBodies = []
        if (op.startsWith('inspect')) for (const method of ['GET','HEAD']) {
          const reply = await route.fetch(new Request(url,{method}),p)
          status.push(reply.status)
          fileBodies.push(reply.ok ? await reply.text() : null)
        }
        rows.push({timeline:allowed(p.principal,'session/events'),status,fileBodies,handlerVisits:visits})
      }
      return rows
    })
  await compareInputs(new URL('../../lean/properties/isolation/unit25-revocation/.lake/build/bin/unit25-judge', import.meta.url),
    '--job-visibility', words([true, false], 4), events => events.map(withdrawn => {
      shared = !withdrawn
      return [allowed(owner, 'job/follow'), allowed(viewer, 'job/follow')]
    }))
  await settled()
} finally { try { await ctx.fiber.dispose() } finally { await files.dispose() } }
