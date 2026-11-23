import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { chromium,type Browser,type WebSocketRoute } from 'playwright'
import { expect,it } from 'vitest'
import type { JobHandle } from '@deepseek-ai/dsh-jobs'
import { launchWebScaffold,seedSession,type WebScaffold } from './scaffold.ts'
import { newEnglishPage,showSessionPanel } from './support.ts'

const fixture = fileURLToPath(new URL('../../../snapshots/web/fresh-round-trip/session.v2.jsonl',import.meta.url))
it.each(['retained','evicted'])('shows the actual job reconnect gap in Chrome (%s)',async mode => {
  const world = await mkdtemp(join(tmpdir(),'u40screen-'))
  let browser:Browser | undefined, scaffold:WebScaffold | undefined
  const done = Promise.withResolvers<{status:'completed'}>()
  try {
    const overlay = join(world,'overlay.yml')
    await writeFile(overlay,`- id: jobs\n  config:\n    retainBytes: ${mode === 'evicted' ? 12 : 64}\n`)
    scaffold = await launchWebScaffold({extraOverlayPath:overlay})
    const owner = await seedSession(scaffold,await readFile(fixture,'utf8'),'u40-screen-'+mode)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch(existsSync(chrome) ? {executablePath:chrome} : {})
    const page = await newEnglishPage(browser)
    const opens:{client:WebSocketRoute;server:WebSocketRoute;from?:number;earliest?:number}[] = []
    await page.routeWebSocket('**/api/remote.mux',client => {
      const server = client.connectToServer()
      const streamIds = new Map<string,number>()
      client.onMessage(raw => {
        const f = JSON.parse(String(raw))
        if (f.type === 'open' && f.endpoint === 'job/follow') {
          streamIds.set(f.streamId,opens.length)
          opens.push({client,server,from:f.payload.args.request.from})
        }
        server.send(raw)
      })
      server.onMessage(raw => {
        const f = JSON.parse(String(raw))
        const index = streamIds.get(f.streamId)
        if (index !== undefined && f.type === 'item' && f.value.type === 'opened') opens[index].earliest = f.value.job.output.earliest
        client.send(raw)
      })
    })
    await page.goto(scaffold.authenticatedUrl)
    await page.locator('[role="treeitem"]').first().click()
    await page.locator('[role="treeitem"]').nth(1).click()
    await expect.poll(() => !!scaffold!.ctx.agents.get(owner)).toBe(true)
    await showSessionPanel(page)
    let handle:JobHandle | undefined
    scaffold.ctx.jobs.start({owner,label:'U40_CHROME',kind:'bash',run(job){
      handle = job
      job.append('头\n',{channel:'stdout'})
      return {done:done.promise,cancel:() => done.resolve({status:'completed'})}
    }})
    const panel = page.locator('[data-session-panel-section="background-jobs"]')
    await panel.getByRole('button',{name:/Show live output/}).click()
    await panel.getByText('头',{exact:true}).waitFor()
    expect(opens.length).toBe(1)
    const screen = () => panel.innerText().then(text => text.match(/头|甲甲|乙乙|丙丙/gu) ?? [])
    const plan = JSON.parse(execFileSync(process.env.DSH_U40_LEAN!, ['--screen'], {
      input:JSON.stringify({id:1,input:mode === 'evicted' ? 12 : 64})+'\n',encoding:'utf8',
    })).output
    const view = async () => ({text:await screen(),notice:await panel.getByText('… earlier output dropped …',{exact:true}).isVisible()})
    expect(await view()).toEqual(plan[0])
    const socket = opens[0]
    // Close both ends of the first physical connection, then append before Chrome reconnects.
    await Promise.all([socket.client.close({code:1012,reason:'test disconnect'}),socket.server.close({code:1012,reason:'test disconnect'})])
    expect(await view()).toEqual(plan[1])
    for (const text of ['甲甲','乙乙','丙丙']) handle!.append(text,{channel:'stdout'})

    await expect.poll(async () => (await screen()).at(-1),{timeout:16000}).toBe('丙丙')
    expect(await view()).toEqual(plan[2])
    const resume = opens.at(-1)!
    const trace = {cursor:resume.from,earliest:resume.earliest,notice:await panel.getByText('… earlier output dropped …',{exact:true}).isVisible(),text:await screen()}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(process.env.DSH_U40_LEAN!,{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply),JSON.stringify(output)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace,notice:!trace.notice},'gap notice')
    judge({...trace,text:[...trace.text,'丙丙']},'displayed chunks')
  } finally {
    done.resolve({status:'completed'})
    try { await browser?.close() } finally {
      try { await scaffold?.close() } finally { await rm(world,{recursive:true,force:true}) }
    }
  }
},65000)
