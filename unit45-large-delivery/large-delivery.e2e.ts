import { execFileSync } from 'node:child_process'
import { createHash, randomBytes } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium,type Browser } from 'playwright'
import { expect,it } from 'vitest'
import { seedDelivery, downloadWithCheckpoints } from './seeded-delivery.ts'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { newEnglishPage } from '../support.ts'

const limit = 4*1024*1024
const digest = (b:Buffer) => createHash('sha256').update(b).digest('hex')
it.each(['exact','over'])('downloads an original file through the real delivery card (%s)', async mode => {
  const world = await mkdtemp(join(tmpdir(),'u45-'))
  let scaffold:WebScaffold | undefined, browser:Browser | undefined
  try {
    const overlay = join(world,'overlay.yml')
    await writeFile(overlay,`- id: workspace-files
  config:
    maxFileBytes: ${limit}
`)
    scaffold = await launchWebScaffold({extraOverlayPath:overlay})
    const filename = 'U45-'+mode+'.bin', path = join(scaffold.workspaceCwd,filename)
    const bytes = randomBytes(limit + Number(mode === 'over'))
    await writeFile(path,bytes)
    const id = await seedDelivery(scaffold,'u45-'+mode,path)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch(existsSync(chrome) ? {executablePath:chrome} : {})
    const page = await newEnglishPage(browser)
    const files:string[] = []
    page.on('download',d => files.push(d.suggestedFilename()))
    await page.goto(scaffold.authenticatedUrl)
    await page.locator('[role="treeitem"]').first().click()
    await page.locator('[role="treeitem"]').nth(1).click()
    const card = page.locator('[data-turn-tail="1"] [data-presented-file]').filter({hasText:filename})
    await card.getByRole('button',{name:/^Preview /u}).click({button:'right'})
    const download = page.getByRole('menuitem',{name:'Download',exact:true})
    const fail = page.getByText('Could not save. Check the source and destination, then retry.',{exact:true})
    const browserInput = {limit, size:bytes.length, digest:digest(bytes)}
    const frames = JSON.parse(execFileSync(process.env.DSH_U45_LEAN!, ['--transfer'], {
      input: JSON.stringify({id:1,input:browserInput}) + '\n', encoding:'utf8',
    })).output
    let index = 0
    async function sample() {
      expect({downloads:files.length, digest:downloaded, failed:await fail.count()>0,
        card:await card.isVisible()}).toEqual(frames[index++])
    }
    let downloaded:string | null = null
    if (mode === 'exact') {
      const [saved] = await Promise.all([page.waitForEvent('download'),downloadWithCheckpoints(page, download, sample)])
      expect(saved.suggestedFilename()).toBe(filename)
      const original = await readFile(await saved.path())
      expect(original.equals(bytes)).toBe(true)
      downloaded = digest(original)
    } else {
      await downloadWithCheckpoints(page, download, sample)
      await fail.first().waitFor()
    }
    await sample()
    expect(index).toBe(frames.length)
    const journal = await readPersistedEvents(scaffold,id)
    expect(journal.filter(e => e.type === 'deliverables/presented').map(e => e.data.files)).toEqual([[{path}]])
    const trace = {limit,size:bytes.length,original:digest(bytes),downloaded,downloads:files.length,
      refused:await fail.count()>0,card:await card.count() === 1}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(process.env.DSH_U45_LEAN!,{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace,downloaded:mode === 'over' ? trace.original : '0'.repeat(64)},'content')
    judge({...trace,downloads:files.length+1},'browser outcome')
    judge({...trace,card:false},'delivery record')
  } finally {
    try { await browser?.close() } finally {
      try { await scaffold?.close() } finally { await rm(world,{recursive:true,force:true}) }
    }
  }
},60000)
