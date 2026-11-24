import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { tmpdir } from 'node:os'
import { expect,it } from 'vitest'
import WebSocket from 'ws'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { model } from './unknown-result-provider.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

const unit = process.env.DSH_UNIT46_DIR!
const wait = {timeout:12000}
async function observe(url:string,sessionId:string) {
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
it.each(['pending','settled'])('keeps a single admission across disconnect, stop, crash and redelivery (%s)',async mode => {
  const plan = JSON.parse(execFileSync(join(unit, '../../../lean/properties/turns/unit46-stop-crash-redelivery/.lake/build/bin/unit46-judge'), ['--predict'], {
    input: JSON.stringify({id: 1, input: mode === 'settled'}) + '\n', encoding: 'utf8',
  })).output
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
    const frames = JSON.parse(execFileSync(join(unit,'../../../lean/properties/turns/unit46-stop-crash-redelivery/.lake/build/bin/unit46-judge'), ['--steps'], {
      input: JSON.stringify({id: 1, input: ops}) + '\n', encoding: 'utf8',
    })).output
    let cursor = 0
    let messageId: string | undefined
    async function check(op: string, h: Awaited<ReturnType<typeof boot>>) {
      expect(ops[cursor]).toBe(op)
      const {records} = await h.rpc<{records:{event:SessionEvent}[]}>('session/events',
        {address:{kind:'session',sessionId}, maxMessages:80})
      const log = records.map(r => r.event)
      const users = log.flatMap(e => e.type === 'user/message' && e.data.source.kind === 'user' ? [e.data] : [])
      messageId ??= users[0]?.id
      for (const user of users) {
        expect(user.id).toBe(messageId)
        expect(user.source).toMatchObject({rpcId: req.requestId})
      }
      const effects = (await readFile(join(world,'effects'),'utf8')).trim().split('\n').filter(Boolean).map(line => JSON.parse(line)[1])
      expect({users: users.length, requests:provider.seen.length, effects,
        calls:log.flatMap(e => e.type === 'tool/call' ? [e.data.callId] : []),
        codes:log.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code] : []),
        ends:log.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : []),
      }).toEqual(frames[cursor++])
    }
    const socket = await observe(a.url,sessionId)
    sockets.push(socket)
    expect(await a.rpc('session/prompt',req)).toEqual({accepted:true})
    const checkpoint = (boundary:string) => a.host.messages.some(m => m.sessionId === sessionId && m.boundary === boundary)
    await expect.poll(() => checkpoint('effect-durable'),wait).toBe(true)
    await check('deliver', a)
    const disconnected = new Promise<void>(ok => socket.once('close',() => ok()))
    socket.terminate()
    await disconnected
    await check('disconnect', a)
    expect(await a.rpc('session/prompt',req)).toEqual({accepted:true})
    await check('deliver', a)
    expect(await a.rpc('session/cancel',{sessionId})).toEqual({accepted:true})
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
    const source = human(original)[0].data
    expect(source.source.rpcId).toBe(req.requestId)
    expect(original.filter(e => e.type === 'turn/end')).toHaveLength(mode === 'settled' ? 1 : 0)
    const checkpointRows = (rows: SessionEvent[]) => ({users: human(rows).length,
      code: rows.flatMap(e => e.type === 'tool/result' ? [e.data.error?.code] : []).at(-1) ?? null})
    expect(checkpointRows(original)).toEqual(plan[0])
    await a.host.crash()
    const recovered:SessionEvent[][] = []
    for (let n=0;n<2;n++) {
      const b = await boot()
      await check('crash', b) // first readable prefix of the new Host
      sockets.push(await observe(b.url,sessionId))
      await check('reconnect', b)
      expect(await b.rpc('session/prompt',req)).toEqual({accepted:true})
      await check('deliver', b)
      await b.host.flush(sessionId)
      const rows = await physicalLog(sessions,sessionId)
      expect(rows.slice(0,original.length)).toEqual(original)
      expect(human(rows)).toEqual(human(original))
      expect(checkpointRows(rows)).toEqual(plan[n+1])
      recovered.push(rows)
      if (n === 0) await b.host.crash()
    }
    expect(cursor).toBe(ops.length)
    const [first,last] = recovered
    const endings = (rows:SessionEvent[]) => rows.flatMap(e => e.type === 'turn/end' ? [e.data.reason.kind] : [])
    expect(endings(first)).toHaveLength(1)
    expect(endings(last)).toHaveLength(1)
    const calls = last.filter(e => e.type === 'tool/call'), results = last.filter(e => e.type === 'tool/result')
    expect(calls).toHaveLength(1)
    expect(results).toHaveLength(1)
    expect(results[0].data.message.toolCallId).toBe(calls[0].data.callId)
    expect(results[0].sourceEventSeqs).toHaveLength(1)
    const physicalEffects = (await readFile(join(world,'effects'),'utf8')).trim().split('\n').map(line => JSON.parse(line))
    expect(physicalEffects.map(([pid]) => pid)).toEqual([a.host.pid])
    expect(provider.errors).toEqual([])
    const trace = {admitted:human(last).length,modelRequests:provider.seen.length,effectIds:physicalEffects.map(([,id]) => id),
      resultCode:results[0].data.error?.code,resultSource:results[0].sourceEventSeqs![0],callSeq:calls[0].seq,
      ending:endings(first)[0],lastEnding:endings(last)[0],oldId:source.id,restoredId:human(last)[0].data.id}
    function judge(output:object,reason?:string) {
      const reply=execFileSync(join(unit,'../../../lean/properties/turns/unit46-stop-crash-redelivery/.lake/build/bin/unit46-judge'),{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply),JSON.stringify(output)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace,restoredId:'changed'},'admission')
    judge({...trace,effectIds:[...trace.effectIds,'u39-old']},'replay')
    judge({...trace,lastEnding:'completed'},'terminal')
    judge({...trace,resultSource:trace.callSeq+1},'result')
  } finally {
    for (const socket of sockets) socket.terminate()
    await writeFile(join(world,'release'),'cleanup')
    try {await Promise.all(hosts.map(h => h.close()))} finally {
      try {await provider.close()} finally {await rm(world,{recursive:true,force:true})}
    }
  }
},65000)
