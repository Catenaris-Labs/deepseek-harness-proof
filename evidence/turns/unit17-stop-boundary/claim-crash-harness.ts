import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { inboxProjectionDefinition as inbox } from '../../../../packages/core/agent-loop/src/inbox.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

export async function observeClaimCrash(mode: 'partial' | 'discard') {
  const world = await realpath(await mkdtemp(join(tmpdir(), 'claim-crash-')))
  const workspace = join(world, 'workspace'), store = join(world, 'store'), overlay = join(world, 'overlay.yml')
  const children: RealHost[] = []
  async function start(writer = false) {
    // All writer calls are stopped at agent/request, and retries on the readers are duplicates.
    const host = launchWebHost(world, 'http://127.0.0.1:1', overlay, { DSH_CLAIM_CRASH: writer ? mode : '' })
    children.push(host)
    return {host, rpc: await authenticate(await host.ready)}
  }
  try {
    await mkdir(workspace)
    for (const file of ['crash-barrier.mjs','claim-crash-probe.mjs']) {
      await copyFile(new URL('./' + file, import.meta.url), join(world, file))
    }
    await writeFile(overlay, [
      '- id: session-persistence-jsonl', '  config:', '    root: ' + JSON.stringify(store), '    compression: none',
      '- id: session-title-llm', '  disabled: true', '- id: session-log-deepseek', '  config:', '    enabled: false',
      '- insert:', '    - id: flush-probe', '      name: ./crash-barrier.mjs',
      '    - id: claim-crash-probe', '      name: ./claim-crash-probe.mjs', '',
    ].join('\n'))
    const first = await start(true)
    const {workspace: created} = await first.rpc<{ workspace: { workspaceId: string } }>('workspace/create', {path: workspace})
    const {sessionId} = await first.rpc<{sessionId: string}>('session/create', {workspaceId: created.workspaceId})
    const request = {sessionId, requestId: randomUUID(), mode: 'queue', content: [{type:'text', text:'CLAIM_TURN'}]}
    expect(await first.rpc('session/prompt', request)).toEqual({accepted:true})
    await expect.poll(() => first.host.messages.some(m => m.boundary === 'claimed' && m.sessionId === sessionId),
      {timeout: 17000}).toBe(true)
    const claims = await physicalLog(store, sessionId)
    const inserted = claims.flatMap(e => e.type === 'agent/inbox/spliced' ? e.data.inserted : [])
    const [step,turn] = ['CLAIM_STEP','CLAIM_TURN'].map(text => inserted.find(m => m.content.some(b => b.type === 'text' && b.text === text))!)
    expect([step?.id,turn?.id]).toEqual([expect.any(String),expect.any(String)])
    const queues = (events: SessionEvent[]) => events.reduce((state,e) => inbox.apply(state,e),inbox.init())
    expect(queues(claims)).toEqual({'next-step':[], 'next-turn':[]})
    expect(claims.filter(e => e.type === 'step/start')).toHaveLength(1)
    first.host.releaseClaim()
    await first.host.waitForCrash()
    const prefix = await physicalLog(store,sessionId)
    const splices = (events: SessionEvent[]) => events.flatMap(e => e.type === 'agent/inbox/spliced' ? [e.data] : [])
    expect(prefix.slice(0,claims.length)).toEqual(claims)
    expect(prefix.some(e => ['step/end','turn/end','user/message'].includes(e.type))).toBe(false)
    expect(splices(prefix.slice(claims.length))).toEqual(mode === 'partial' ? [{target:'next-step',start:0,inserted:[step]}] : [])
    const coldOpens = []
    let repaired: SessionEvent[] | undefined
    for (let pass = 0; pass < 2; pass++) {
      const cold = await start()
      // Duplicate submission obtains a real write handle, materializes repair, and cannot start another turn.
      expect(await cold.rpc('session/prompt',request)).toEqual({accepted:true})
      await cold.host.flush(sessionId)
      const log = await physicalLog(store,sessionId)
      expect(log.slice(0,prefix.length)).toEqual(prefix)
      coldOpens.push({log, queues: queues(log), restores: splices(log.slice(prefix.length))})
      expect(log.filter(e => e.type === 'step/end')).toHaveLength(1)
      expect(log.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : [])).toEqual(['interrupted'])
      expect(log.filter(e => e.type === 'turn/start')).toHaveLength(1)
      expect(log.filter(e => e.type === 'user/message')).toHaveLength(0)
      if (repaired) expect(log.slice(0,repaired.length)).toEqual(repaired)
      repaired = log
      if (pass === 0) await cold.host.crash()
    }
    expect(new Set(children.map(h => h.pid)).size).toBe(3)
    return {sessionId, prefix, step, turn, coldOpens}
  } finally {
    try { for (const child of children.reverse()) await child.close() }
    finally { await rm(world,{recursive:true,force:true}) }
  }
}
