import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { tmpdir } from 'node:os'
import { expect,it } from 'vitest'
import WebSocket from 'ws'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { model } from './unknown-result-provider.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const unit = process.env.DSH_UNIT46_DIR!
const wait = {timeout:12000}
async function follow(url:string,sessionId:string) {
  const login = await fetch(url,{redirect:'manual'})
  const cookie = login.headers.get('set-cookie')!.split(';')[0]
  const endpoint = new URL('/api/remote.mux',url)
  endpoint.protocol = 'ws:'
  const socket = new WebSocket(endpoint,{headers:{cookie}})
  const streamId = randomUUID()
  let opened = false
  socket.on('error',() => {})
  socket.once('open',() => socket.send(JSON.stringify({type:'open',streamId,endpoint:'session/follow',
    payload:{args:{request:{address:{kind:'session',sessionId},maxMessages:80,assistantStream:true}}}})))
  socket.on('message',raw => {
    const frame = JSON.parse(raw.toString())
    if (frame.streamId === streamId && frame.type === 'item' && frame.value.type === 'snapshot') opened = true
  })
  try {
    await expect.poll(() => opened,wait).toBe(true)
    return socket
  } catch (error) {socket.terminate();throw error}
}
// Observe one stop/crash interleaving. Hosts are reported as `first`, `second`, `third`;
// nothing here consults the model.
async function observe({ mode }: { mode: string }) {
  const world = await realpath(await mkdtemp(join(tmpdir(),'u46-')))
  const provider = await model()
  const hosts:RealHost[] = [], sockets:WebSocket[] = []
  try {
    const workspace = join(world,'workspace'),sessions = join(world,'sessions'),overlay = join(world,'overlay.yml')
    await Promise.all([mkdir(workspace),writeFile(join(world,'effects'),''),
      copyFile(join(unit,'probe.mjs'),join(world,'probe.mjs')),
      copyFile(join(unit,'../../recovery/unit21-host-crash-recovery/crash-barrier.mjs'),join(world,'flush.mjs'))])
    await writeFile(overlay,`- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(sessions)}
    compression: none
- id: session-title-llm
  disabled: true
- id: session-log-deepseek
  config:
    enabled: false
- insert:
    - id: u46-probe
      name: ./probe.mjs
    - id: u46-flush
      name: ./flush.mjs
`)
    async function boot() {
      const host = launchWebHost(world,provider.url,overlay,{DSH_U46_ROOT:world})
      hosts.push(host)
      const url = await host.ready
      return {host,url,rpc:await authenticate(url)}
    }
    const a = await boot()
    const {workspace:{workspaceId}} = await a.rpc<{workspace:{workspaceId:string}}>('workspace/create',{path:workspace})
    const {sessionId} = await a.rpc<{sessionId:string}>('session/create',{workspaceId})
    const req = {sessionId,requestId:randomUUID(),mode:'queue',content:[{type:'text',text:'U39_ORIGINAL'}]}
    const ops = ['deliver','disconnect','deliver','stop', ...(mode === 'settled' ? ['drain'] : []),
      'crash','reconnect','deliver','crash','reconnect','deliver']
    const frames: unknown[] = []
    const receipts: unknown[] = []
    let messageId: string | undefined
    async function check(op: string, h: Awaited<ReturnType<typeof boot>>) {
      const {records} = await h.rpc<{records:{event:SessionEvent}[]}>('session/events',
        {address:{kind:'session',sessionId}, maxMessages:80})
      const log = records.map(r => r.event)
      const users = log.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'user' ? [e.data] : [])
      messageId ??= users[0]?.id
      const effects = (await readFile(join(world,'effects'),'utf8')).trim().split('\n').filter(Boolean).map(line => JSON.parse(line)[1])
      frames.push({op, users: users.length, sameMessage: users.every(u => u.id === messageId && u.source.kind === 'user' && u.source.rpcId === req.requestId),
        requests:provider.seen.length, effects,
        calls:log.flatMap(e => e.type === 'tool/call' ? [e.data.callId] : []),
        codes:log.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code] : []),
        ends:log.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : []),
      })
    }
    const socket = await follow(a.url,sessionId)
    sockets.push(socket)
    receipts.push(await a.rpc('session/prompt',req))
    const checkpoint = (boundary:string) => a.host.messages.some(m => m.sessionId === sessionId && m.boundary === boundary)
    await expect.poll(() => checkpoint('effect-durable'),wait).toBe(true)
    await check('deliver', a)
    const disconnected = new Promise<void>(ok => socket.once('close',() => ok()))
    socket.terminate()
    await disconnected
    await check('disconnect', a)
    receipts.push(await a.rpc('session/prompt',req))
    await check('deliver', a)
    receipts.push(await a.rpc('session/cancel',{sessionId}))
    await expect.poll(() => checkpoint('abort-received'),wait).toBe(true)
    await check('stop', a)
    if (mode === 'settled') {
      await writeFile(join(world,'release'),'release')
      await expect.poll(async () => (await a.rpc<{running:boolean}>('session/state',{sessionId})).running,wait).toBe(false)
      await check('drain', a)
    }
    await a.host.flush(sessionId)
    const original = await physicalLog(sessions,sessionId)
    const human = (events:readonly SessionEvent[]) => events.filter(e => e.type === 'user/message' && e.data.source.kind === 'user')
    const summary = (rows: SessionEvent[]) => ({users: human(rows).length,
      code: rows.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code] : []).at(-1) ?? null,
      ends: rows.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : [])})
    const beforeCrash = summary(original)
    await a.host.crash()
    const recovered:SessionEvent[][] = []
    const reopened: unknown[] = []
    for (let n=0;n<2;n++) {
      const b = await boot()
      await check('crash', b) // first readable prefix of the new Host
      sockets.push(await follow(b.url,sessionId))
      await check('reconnect', b)
      receipts.push(await b.rpc('session/prompt',req))
      await check('deliver', b)
      await b.host.flush(sessionId)
      const rows = await physicalLog(sessions,sessionId)
      reopened.push({ prefixKept: JSON.stringify(rows.slice(0,original.length)) === JSON.stringify(original),
        sameUsers: JSON.stringify(human(rows)) === JSON.stringify(human(original)), ...summary(rows) })
      recovered.push(rows)
      if (n === 0) await b.host.crash()
    }
    const last = recovered[1]
    const calls = last.filter(e => e.type === 'tool/call'), results = last.filter(e => e.type === 'tool/result')
    const pid = (n: number) => ['first', 'second', 'third'][hosts.findIndex(h => h.pid === n)] ?? 'other'
    const physicalEffects = (await readFile(join(world,'effects'),'utf8')).trim().split('\n').map(line => JSON.parse(line) as [number, string])
    return { receipts, frames, beforeCrash, reopened, calls: calls.length,
      results: results.map(r => ({ sameCall: r.data.message.toolCallId === calls[0]?.data.callId,
        linked: JSON.stringify(r.sourceEventSeqs) === JSON.stringify([calls[0]?.seq]), code: r.data.error?.code ?? null })),
      effects: physicalEffects.map(([n, id]) => [pid(n), id]), modelRequests: provider.seen.length, providerErrors: provider.errors }
  } finally {
    for (const socket of sockets) socket.terminate()
    await writeFile(join(world,'release'),'cleanup')
    try {await Promise.all(hosts.map(h => h.close()))} finally {
      try {await provider.close()} finally {await rm(world,{recursive:true,force:true})}
    }
  }
}

const modes = ['pending', 'settled'].map(mode => ({ mode }))
const inputs = (requestedInputs() as typeof modes | undefined) ?? modes
it.each(inputs)('keeps a single admission across disconnect, stop, crash and redelivery ($mode)', input =>
  compareInputs(pathToFileURL(join(unit, '../../../lean/properties/turns/unit46-stop-crash-redelivery/.lake/build/bin/unit46-judge')),
    '--observe', [input], observe), 65_000)
