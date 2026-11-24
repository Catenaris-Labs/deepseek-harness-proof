import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { copyFile, mkdtemp, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect, it } from 'vitest'
import WebSocket from 'ws'
import type { JobFollowFrame } from '@deepseek-ai/dsh-api-job-controller/types'
import { launchWebHost, type RealHost } from './web-host.ts'

const unit = process.env.DSH_UNIT40_DIR!
async function follow(url: string, jobId: string, from?: number) {
  const login = await fetch(url,{redirect:'manual'})
  expect(login.status).toBe(303)
  const cookie = login.headers.get('set-cookie')!.split(';')[0]
  const endpoint = new URL('/api/remote.mux',url)
  endpoint.protocol = 'ws:'
  const ws = new WebSocket(endpoint,{headers:{cookie}})
  const streamId = randomUUID()
  const frames: JobFollowFrame[] = []
  const errors: string[] = []
  let ended = false
  ws.on('error',err => errors.push(String(err)))
  ws.on('message',raw => {
    const frame = JSON.parse(raw.toString())
    if (frame.streamId !== streamId) return
    if (frame.type === 'item') frames.push(frame.value)
    if (frame.type === 'error') errors.push(frame.error.message)
    if (frame.type === 'end') ended = true
  })
  ws.once('open',() => ws.send(JSON.stringify({type:'open',streamId,endpoint:'job/follow',payload:{args:{request:{jobId,from}}}})))
  return { frames, errors, ended:() => ended,
    async close() {
      if (ws.readyState === WebSocket.CLOSED) return
      const closed = new Promise<void>(ok => ws.once('close',() => ok()))
      ws.terminate()
      await closed
    } }
}

it.each(['retained','evicted'])('resumes a real follow socket when its cursor is %s',async mode => {
  const world = await realpath(await mkdtemp(join(tmpdir(),'dsh-u40-')))
  const sockets: Awaited<ReturnType<typeof follow>>[] = []
  let host: RealHost | undefined
  try {
    await copyFile(join(unit,'producer.mjs'),join(world,'producer.mjs'))
    const overlay = join(world,'overlay.yml')
    await writeFile(overlay,`- id: jobs
  config:
    retainBytes: ${mode === 'evicted' ? 12 : 64}
    settledRetainBytes: 64
- id: job-controller
  config:
    observeMaxFrameBytes: 6
- insert:
    - id: unit40-job
      name: ./producer.mjs
`)
    host = launchWebHost(world,'http://127.0.0.1:1',overlay,{DSH_U40_GATES:world})
    const url = await host.ready
    const jobId = host.messages.find(m => m.type === 'checkpoint' && m.boundary?.startsWith('bash-'))?.boundary
    expect(jobId).toBeTruthy()
    async function connect(from?: number) {
      const socket = await follow(url,jobId!,from)
      sockets.push(socket)
      return socket
    }
    const plan = JSON.parse(execFileSync(join(unit,'../../../lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-judge'), ['--follow'], {
      input:JSON.stringify({id:1,input:mode === 'evicted' ? 12 : 64})+'\n',encoding:'utf8',
    })).output
    function timeline(frames: JobFollowFrame[]) {
      const events: [string, number, string][] = []
      for (const f of frames) {
        if (f.type === 'opened') events.push(['opened', f.from, f.job.status])
        if (f.type === 'status') events.push(['status', f.job.output.total, f.job.status])
        if (f.type === 'output') {
          if (f.lossy) events.push(['gap', f.chunks[0].at, ''])
          for (const c of f.chunks) events.push([c.channel, c.at, c.text])
        }
      }
      return events
    }
    const first = await connect()
    const outputs = (frames: JobFollowFrame[]) => frames.filter(f => f.type === 'output')
    await expect.poll(() => outputs(first.frames).length).toBe(1)
    expect(first.frames[0]).toMatchObject({type:'opened',from:0,job:{id:jobId,status:'running'}})
    const read = outputs(first.frames)[0]
    expect(read.chunks).toMatchObject([{channel:'stdout',at:0,text:'头\n'}])
    expect(timeline(first.frames)).toEqual(plan[0])
    await first.close()
    await writeFile(join(world,'burst'),'')
    await expect.poll(() => host!.messages.some(m => m.boundary === 'burst-committed')).toBe(true)
    const resumed = await connect(read.next)
    await expect.poll(() => outputs(resumed.frames).at(-1)?.next).toBe(22)
    const anchor = resumed.frames[0]
    if (anchor.type !== 'opened') throw new Error('Reconnect has no initial anchor')
    expect(anchor).toMatchObject({from:read.next,job:{id:jobId,status:'running',output:{total:22}}})
    expect(timeline(resumed.frames)).toEqual(plan[1])
    await writeFile(join(world,'finish'),'')
    await expect.poll(resumed.ended).toBe(true)
    expect(timeline(resumed.frames)).toEqual(plan[2])
    const status = resumed.frames.at(-1)
    if (status?.type !== 'status') throw new Error('Missing final job status')
    expect(status.job).toMatchObject({id:jobId,status:'completed'})
    expect(resumed.frames.slice(1,-1).every(f => f.type === 'output')).toBe(true)
    const received = outputs(resumed.frames)
    expect(received.flatMap(f => f.chunks.map(c => c.channel))).toEqual(mode === 'retained'
      ? ['stderr','stdout','stderr','stdout'] : ['stdout','stderr','stdout'])
    await resumed.close()
    const eof = await connect(received.at(-1)!.next)
    await expect.poll(eof.ended).toBe(true)
    expect(timeline(eof.frames)).toEqual(plan[3])
    expect(eof.frames.map(f => f.type)).toEqual(['opened','status'])
    expect(eof.frames[0]).toMatchObject({from:23,job:{id:jobId,status:'completed'}})
    expect(eof.frames[1]).toMatchObject({job:status.job})
    expect(sockets.flatMap(s => s.errors)).toEqual([])
    const frames = received.map(f => ({next:f.next,lossy:!!f.lossy,chunks:f.chunks.map(c => ({atByte:c.at,value:c.text}))}))
    const trace = {cursor:anchor.from,earliest:anchor.job.output.earliest,frames,terminal:status.job.output.total,eofFrames:outputs(eof.frames).length}
    function judge(output: object,reason?: string) {
      const reply = execFileSync(join(unit,'../../../lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-judge'),
        {input:JSON.stringify({id:1,input:mode,output})+'\n',encoding:'utf8'})
      expect(JSON.parse(reply)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace,frames:[{...frames[0],lossy:!frames[0].lossy},...frames.slice(1)]},'loss flag')
    judge({...trace,frames:[{...frames[0],next:frames[0].next+1},...frames.slice(1)]},'wrong next')
    judge({...trace,frames:[{...frames[0],chunks:[{...frames[0].chunks[0],atByte:0}]},...frames.slice(1)]},'discontinuous bytes')
    judge({...trace,eofFrames:1},'wrong end')
  } catch (error) {
    throw new Error(String(error)+'\n'+JSON.stringify(sockets.map(s => s.errors))+'\n'+host?.log().slice(-1800),{cause:error})
  } finally {
    try { await Promise.all(sockets.map(s => s.close())) } finally {
      try { await host?.close() } finally { await rm(world,{recursive:true,force:true}) }
    }
  }
},45000)
