import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { createAssistantMessage, createSystemMessage, createUserMessage } from '@deepseek-ai/dsh-llm'
import { Session, SESSION_FORMAT_VERSION, type SessionEvent, type SessionId } from '@deepseek-ai/dsh-session'
import { launchWebScaffold, readPersistedEvents, seedSession } from './scaffold.ts'
import { newEnglishPage } from './support.ts'

const wait = {timeout:12000}
const turns = 28
function appendTurn(session:Session,turn:number) {
  session.append('turn/start',{turn})
  session.append('step/start',{turn,step:1})
  if (turn === 1) session.append('system/message',{turn,step:1,message:createSystemMessage('')},{surfaceOp:'append'})
  const label = String(turn).padStart(2,'0')
  session.append('user/message',createUserMessage({content:[{type:'text',text:'U41_Q'+label}],source:{kind:'user'}}),{surfaceOp:'append'})
  session.append('assistant/message',{turn,step:1,stream:[],message:createAssistantMessage({
    content:[{type:'text',text:'U41_A'+label}],source:{provider:'fixture',model:'fixture'}
  })},{surfaceOp:'append'})
  session.append('step/end',{turn,step:1})
  session.append('turn/end',{turn,reason:{kind:'completed'}})
}
const marks = (text:string) => text.match(/U41_[QA]\d{2}/gu) ?? []
function content(events:readonly SessionEvent[]) {
  return events.flatMap(e => e.type === 'user/message' ? marks(JSON.stringify(e.data.content))
    : e.type === 'assistant/message' ? marks(JSON.stringify(e.data.message.content)) : [])
}
it.each(['page-first','live-first'])('merges a live append with a real Chrome history page (%s)', async mode => {
  const scaffold = await launchWebScaffold({})
  let browser:Browser | undefined
  const release = Promise.withResolvers<void>()
  try {
    const seed = Session.create(brandString<SessionId>('template'))
    for (let n=1;n<=turns;n++) appendTurn(seed,n)
    const header = {type:'session',version:SESSION_FORMAT_VERSION,id:'{{sessionId}}',createdAt:0,cwd:'{{cwd}}',delegationDepth:0,isSeeded:false}
    const id = await seedSession(scaffold,[header,...seed.snapshotEvents()].map(row => JSON.stringify(row)).join('\n')+'\n','u41-'+mode)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch(existsSync(chrome) ? {executablePath:chrome} : {})
    const page = await newEnglishPage(browser)
    const snapshots: SessionEvent[][] = []
    const live:SessionEvent[] = []
    page.on('websocket', ws => {
      const ids = new Set<string>()
      ws.on('framesent',({payload}) => {
        const f = JSON.parse(String(payload))
        if (f.endpoint === 'session/follow' && f.payload.args.request.address.sessionId === id) ids.add(f.streamId)
      })
      ws.on('framereceived',({payload}) => {
        const f = JSON.parse(String(payload))
        if (!ids.has(f.streamId) || f.type !== 'item') return
        if (f.value.type === 'snapshot') snapshots.push(f.value.records.map((r:{event:SessionEvent}) => r.event))
        if (f.value.type === 'event') live.push(f.value.event)
      })
    })
    let older:SessionEvent[] | undefined
    let upper:number | undefined
    await page.route('**/api/session/page',async route => {
      const request = route.request().postDataJSON().payload.args.request
      if (request.address.sessionId !== id || request.beforeSeq === undefined) return route.continue()
      const response = await route.fetch()
      try {
        const reply = (await response.json()).result.value
        expect(reply.hasMore).toBe(false)
        expect(reply.cursor).toBe(request.throughSeq)
        upper = request.beforeSeq
        older = reply.records.map((r:{event:SessionEvent}) => r.event)
        await release.promise
        await route.fulfill({response})
      } finally { await response.dispose() }
    })
    await page.goto(scaffold.authenticatedUrl)
    await page.locator('[role="treeitem"]').first().click()
    await page.locator('[role="treeitem"]').nth(1).click()
    await page.getByText('U41_A28',{exact:true}).waitFor()
    const shown = async () => marks(await page.locator('[data-chat-flow]:visible').first().innerText())
    const tail = content(snapshots.at(-1)!)
    expect(tail[0]).not.toBe('U41_Q01')
    const frames = JSON.parse(execFileSync(process.env.DSH_U41_LEAN!, ['--web-pages'], {
      input:JSON.stringify({id:1,input:{turns,olderCount:2*turns-tail.length,liveFirst:mode === 'live-first'}})+'\n',encoding:'utf8',
    })).output
    expect(await shown()).toEqual(frames[0])
    expect(tail).toEqual(frames[0])
    await page.locator('[data-chat-history] button').evaluate((b:HTMLButtonElement) => b.click())
    await expect.poll(() => !!older,wait).toBe(true)
    expect(upper).toBe(snapshots.at(-1)![0].seq)
    expect(older!.every(e => e.seq < upper!)).toBe(true)
    const old = content(older!)
    if (mode === 'page-first') {
      release.resolve()
      await expect.poll(shown,wait).toEqual(frames[1])
    }
    const session = scaffold.ctx.sessions.get(id)
    if (!session) throw new Error('Expected a live session')
    appendTurn(session,turns+1)
    await scaffold.ctx.sessions.flush(session)
    const delta = ['U41_Q29','U41_A29']
    await expect.poll(() => content(live),wait).toEqual(delta)
    if (mode === 'live-first') {
      await expect.poll(shown,wait).toEqual(frames[1])
      release.resolve()
    }
    const disk = content(await readPersistedEvents(scaffold,id))
    expect(disk).toEqual(Array.from({length:29},(_,i) => String(i+1).padStart(2,'0')).flatMap(s => ['U41_Q'+s,'U41_A'+s]))
    await expect.poll(shown,wait).toEqual(frames[2])
    expect(disk).toEqual(frames[3])
    const trace = {older:old,tail,live:content(live),screen:await shown(),disk}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(process.env.DSH_U41_LEAN!,{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    // Drop the same durable message everywhere. Channel-to-channel equality
    // alone would accept this trace. The producer schedule still contains it.
    const omitted = trace.older[0]!
    judge({...trace, older:trace.older.slice(1), screen:trace.screen.filter(x => x !== omitted),
      disk:trace.disk.filter(x => x !== omitted)}, 'producer input')
    judge({...trace,screen:[...trace.screen,...delta]},'display')
    judge({...trace,screen:trace.screen.slice(1)},'display')
    judge({...trace,disk:disk.toReversed()},'journal')
  } finally {
    release.resolve()
    try { await browser?.close() } finally { await scaffold.close() }
  }
},90000)
