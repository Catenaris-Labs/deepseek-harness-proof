import { createHash, randomBytes } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium,type Browser } from 'playwright'
import { expect,it } from 'vitest'
import { seedDelivery, downloadWithCheckpoints } from './seeded-delivery.ts'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const limit = 4*1024*1024
const digest = (b:Buffer) => createHash('sha256').update(b).digest('hex')
// smh may ask for one size; the observation is compared by smh.
const inputs = (requestedInputs() as { mode: string }[] | undefined) ?? [{ mode: 'exact' }, { mode: 'over' }]

async function observeDownload({ mode }: { mode: string }) {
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
    const original = digest(bytes)
    const frames: object[] = []
    async function sample() {
      frames.push({downloads:files.length, matches:downloaded === null ? null : downloaded === original,
        failed:await fail.count()>0, card:await card.isVisible()})
    }
    let downloaded:string | null = null
    if (mode === 'exact') {
      const [saved] = await Promise.all([page.waitForEvent('download'),downloadWithCheckpoints(page, download, sample)])
      expect(saved.suggestedFilename()).toBe(filename)
      downloaded = digest(await readFile(await saved.path()))
    } else {
      await downloadWithCheckpoints(page, download, sample)
      await fail.first().waitFor().catch(() => {})
    }
    await sample()
    const journal = await readPersistedEvents(scaffold,id)
    const recordKept = JSON.stringify(journal.filter(e => e.type === 'deliverables/presented').map(e => e.data.files))
      === JSON.stringify([[{path}]])
    return { frames, overLimit: bytes.length > limit, downloaded: downloaded === null ? null : downloaded === original,
      downloads: files.length, refused: await fail.count() > 0, card: await card.count() === 1, recordKept }
  } finally {
    try { await browser?.close() } finally {
      try { await scaffold?.close() } finally { await rm(world,{recursive:true,force:true}) }
    }
  }
}

it.each(inputs)('downloads an original file through the real delivery card ($mode)', input => {
  const binary = process.env.DSH_U45_LEAN
  if (!binary) throw new Error('Run this suite through evidence/delivery/unit45-large-delivery/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeDownload)
}, 60000)
