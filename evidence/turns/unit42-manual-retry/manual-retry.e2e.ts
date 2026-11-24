import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { copyFile, mkdir, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { createServer, type ServerResponse } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'

const wait = {timeout:10000}
const unit = process.env.DSH_UNIT42_DIR!
it.each(['timeout','stop-first','server-first'])('settles provider failure and manual continuation (%s)',async mode => {
  const world = await realpath(await mkdtemp(join(tmpdir(),'dsh-u42-')))
  const requests:string[] = []
  const releaseRetry = Promise.withResolvers<void>()
  let pending:ServerResponse | undefined
  let closed = false
  const provider = createServer(async (req,res) => {
    if (!req.url?.endsWith('/messages')) { res.writeHead(404).end(); return }
    let data = ''
    for await (const chunk of req) data += chunk
    requests.push(data)
    if (requests.length === 1) {
      pending = res
      res.once('close',() => { closed = true })
      if (mode === 'timeout') {
        res.writeHead(200,{'content-type':'text/event-stream'})
        res.flushHeaders()
      }
      return
    }
    await releaseRetry.promise
    res.writeHead(200,{'content-type':'text/event-stream'})
    for (const event of [
      {type:'message_start',message:{id:randomUUID(),usage:{input_tokens:4,output_tokens:0}}},
      {type:'content_block_start',index:0,content_block:{type:'text',text:'U42_DONE'}},
      {type:'content_block_stop',index:0},
      {type:'message_delta',delta:{stop_reason:'end_turn'},usage:{output_tokens:2}},
      {type:'message_stop'},
    ]) res.write('data: '+JSON.stringify(event)+'\n\n')
    res.end()
  })
  let host:RealHost | undefined
  try {
    await new Promise<void>((ok,fail) => {provider.once('error',fail);provider.listen(0,'127.0.0.1',ok)})
    const addr = provider.address()
    if (!addr || typeof addr === 'string') throw new Error('Missing provider address')
    const workspace = join(world,'workspace'), sessions = join(world,'sessions'), overlay = join(world,'overlay.yml')
    await mkdir(workspace)
    await copyFile(join(unit,'../../recovery/unit21-host-crash-recovery/crash-barrier.mjs'),join(world,'flush.mjs'))
    await writeFile(overlay,`- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(sessions)}
    compression: none
- id: session-title-llm
  disabled: true
- id: session-log-deepseek
  config:
    enabled: false
- id: llm-deepseek
  config:
    streamIdleTimeoutMs: ${mode === 'timeout' ? 350 : 15000}
    retryPolicy:
      mode: normal
      maxRetries: 0
- insert:
    - id: u42-flush
      name: ./flush.mjs
`)
    host = launchWebHost(world,'http://127.0.0.1:'+addr.port,overlay)
    const rpc = await authenticate(await host.ready)
    const {workspace:{workspaceId}} = await rpc<{workspace:{workspaceId:string}}>('workspace/create',{path:workspace})
    const {sessionId} = await rpc<{sessionId:string}>('session/create',{workspaceId})
    const prompt = (content:object[]) => ({sessionId,requestId:randomUUID(),mode:'queue',content})
    async function resume(request:ReturnType<typeof prompt>) {
      try { return (await rpc<{accepted:boolean}>('session/prompt',request)).accepted }
      catch (err) {
        if (!String(err).match(/empty|continu|retry|failed turn|invalid.prompt/i)) throw err
        return false
      }
    }
    const reasons = (events:readonly SessionEvent[]) => events.flatMap(e => e.type === 'turn/end'
      ? [e.data.reason.kind === 'error' ? e.data.reason.error.code : e.data.reason.kind] : [])
    async function history() {
      const log = await rpc<{records:{event:SessionEvent}[]}>('session/events',{address:{kind:'session',sessionId},maxMessages:80})
      return log.records.map(r => r.event)
    }
    const ops = ['admitted', ...(mode === 'stop-first' ? ['cancel','server'] :
      mode === 'timeout' ? ['timeout'] : ['server','cancel']), 'retry',
      ...(mode === 'stop-first' ? [] : ['repeatRetry','complete','repeatRetry']), 'fresh']
    const frames = JSON.parse(execFileSync(join(unit,'../../../lean/properties/turns/unit42-manual-retry/.lake/build/bin/unit42-judge'), ['--rpc-steps'], {
      input: JSON.stringify({id: 1, input: ops}) + '\n', encoding: 'utf8',
    })).output
    let index = 0
    async function check(op: string, receipt: boolean | null = null) {
      expect(op).toBe(ops[index])
      const log = await history()
      const users = log.flatMap(e => e.type === 'user/message' && ['retry','user'].includes(e.data.source.kind) ? [e.data.source.kind] : [])
      expect({receipt, users, endings: reasons(log), requests: requests.length}).toEqual(frames[index++])
    }
    expect(await rpc('session/prompt',prompt([{type:'text',text:'U42_TASK'}]))).toEqual({accepted:true})
    await expect.poll(() => !!pending,wait).toBe(true)
    await check('admitted', true)
    if (mode === 'stop-first') {
      expect(await rpc('session/cancel',{sessionId})).toEqual({accepted:true})
      await expect.poll(async () => reasons(await history()).length,wait).toBe(1)
      await check('cancel')
      // The provider attempts to deliver a fault after its consumer has stopped.
      pending!.writeHead(503).end('unavailable')
    }
    if (mode === 'server-first') pending!.writeHead(503).end('unavailable')
    await expect.poll(async () => reasons(await history()).length,wait).toBe(1)
    await check(mode === 'timeout' ? 'timeout' : 'server')
    if (mode === 'server-first') {
      await rpc('session/cancel',{sessionId})
      await check('cancel')
    }
    await expect.poll(() => closed,wait).toBe(true)
    const retry = prompt([])
    const retryAdmitted = await resume(retry)
    if (retryAdmitted) await expect.poll(() => requests.length,wait).toBe(2)
    await check('retry', retryAdmitted)
    if (retryAdmitted) {
      await check('repeatRetry', await resume(retry))
      releaseRetry.resolve()
      await expect.poll(async () => reasons(await history()).length,wait).toBe(2)
      await check('complete')
      await check('repeatRetry', await resume(retry))
    }
    const finalRefused = !await resume(prompt([]))
    await check('fresh', !finalRefused)
    expect(index).toBe(ops.length)
    await host.flush(sessionId)
    const disk = await physicalLog(sessions,sessionId)
    const users = disk.filter(e => e.type === 'user/message' && (e.data.source.kind === 'user' || e.data.source.kind === 'retry'))
    for (const e of users) {
      if (e.data.source.kind === 'retry') {
        expect(e.data.content).toEqual([])
        expect(e.data.source.rpcId).toBe(retry.requestId)
      } else expect(JSON.stringify(e.data.content)).toContain('U42_TASK')
    }
    for (const body of requests) {
      expect(JSON.stringify(JSON.parse(body).messages).match(/U42_TASK/gu)).toHaveLength(1)
    }
    expect(disk.filter(e => e.type === 'tool/call' || e.type === 'llm/retry')).toEqual([])
    const trace = {endings:reasons(disk),users:users.map(e => e.data.source.kind),requests:requests.length,retryAdmitted,finalRefused}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(join(unit,'../../../lean/properties/turns/unit42-manual-retry/.lake/build/bin/unit42-judge'),{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply),JSON.stringify(output)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace,requests:requests.length+1},'request count')
    judge({...trace,users:[...trace.users,'user']},'duplicate input')
    judge({...trace,endings:[...trace.endings,'aborted']},'terminal')
    judge({...trace,retryAdmitted:!retryAdmitted},'admission')
  } finally {
    releaseRetry.resolve()
    try { await host?.close() } finally {
      const done = new Promise<void>(ok => provider.close(() => ok()))
      provider.closeAllConnections()
      await done
      await rm(world,{recursive:true,force:true})
    }
  }
},50000)
