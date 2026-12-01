import { createHash, randomBytes } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium,type Browser } from 'playwright'
import { expect,it } from 'vitest'
import { launchWebScaffold,type WebScaffold } from '../scaffold.ts'
import { newEnglishPage,REPO_ROOT } from '../support.ts'
import { seedDelivery, downloadWithCheckpoints } from './seeded-delivery.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const unit=process.env.DSH_U47_DIR!
const digest=(b:Buffer)=>createHash('sha256').update(b).digest('hex')
const transports = process.env.DSH_U47_SSH2 ? ['pipe', 'ssh'] : ['pipe']
const cases = transports.flatMap(transport => ['online', 'offline'].map(mode => ({ transport, mode })))
// smh may ask for a subset of the cases; the observation is compared by smh.
const inputs = (requestedInputs() as typeof cases | undefined) ?? cases

async function observeHelper({ transport, mode }: { transport: string; mode: string }) {
  const world=await realpath(await mkdtemp(join(tmpdir(),'u47-')))
  let scaffold:WebScaffold|undefined,browser:Browser|undefined
  try {
    const logical=join(world,'delivery.bin'),source=join(world,'fixture-source.bin'),audit=join(world,'audit')
    const bytes=randomBytes(256*1024+1),hostCopy=Buffer.alloc(bytes.length,0x53)
    // Digests are reported by origin: the helper's file or the Host's same-path copy.
    const origin = (value: string | null) => value === null ? null
      : value === digest(bytes) ? 'source' : value === digest(hostCopy) ? 'host' : 'other'
    const config={logical,source,audit,root:world,lib:join(REPO_ROOT,'packages/ssh/ssh/lib'),transport}
    await Promise.all([writeFile(logical,hostCopy),writeFile(source,bytes),writeFile(audit,'')])
    const overlay=join(world,'overlay.yml')
    await writeFile(overlay,`- id: workspace-files
  isolate:
    fs: u47-data
- insert:
    - id: u47-link
      name: ${JSON.stringify(join(unit,'local-link.mjs'))}
      config: ${JSON.stringify(config)}
    - id: u47-remote-fs
      name: ${JSON.stringify(join(REPO_ROOT,'packages/ssh/fs-ssh/lib/index.js'))}
      isolate:
        fs: u47-data
`)
    scaffold=await launchWebScaffold({extraOverlayPath:overlay})
    await seedDelivery(scaffold,'u47-'+mode,logical)
    const chrome='/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser=await chromium.launch(existsSync(chrome)?{executablePath:chrome}:{})
    const page=await newEnglishPage(browser)
    const downloads:string[]=[]
    page.on('download',d=>downloads.push(d.suggestedFilename()))
    await page.goto(scaffold.authenticatedUrl)
    await page.locator('[role="treeitem"]').first().click()
    await page.locator('[role="treeitem"]').nth(1).click()
    const card=page.locator('[data-presented-file]').filter({hasText:'delivery.bin'})
    await card.getByRole('button',{name:/^Preview /u}).click({button:'right'})
    const action=page.getByRole('menuitem',{name:'Download',exact:true})
    const failure=page.getByText('Could not save. Check the source and destination, then retry.',{exact:true})
    const frames: object[] = []
    async function sample() {
      frames.push({downloads:downloads.length, digest:origin(received), failed:await failure.count()>0,
        card:await card.isVisible()})
    }
    let received:string|null=null
    if (mode==='offline') {
      await writeFile(join(world,'disconnect'),'close at next byte read')
      await downloadWithCheckpoints(page, action, sample)
      await failure.first().waitFor({timeout:12000}).catch(() => {})
    } else {
      const [download]=await Promise.all([page.waitForEvent('download',{timeout:12000}),downloadWithCheckpoints(page, action, sample)])
      expect(download.suggestedFilename()).toBe('delivery.bin')
      received=digest(await readFile(await download.path()))
    }
    await sample()
    const hostCopyUnchanged = (await readFile(logical)).equals(hostCopy)
    const reads=(await readFile(audit,'utf8')).trim().split('\n').filter(Boolean).map(s=>JSON.parse(s))
    const helperProcess = reads.every(r => r.method === 'fs.readBytes' && r.path === source && r.pid > 0 && r.pid !== process.pid)
    if (transport === 'ssh') {
      expect(reads[0]).toMatchObject({signed: 1, commands: 1})
      expect(reads[0].clientPid).toBeGreaterThan(0)
      expect(reads[0].pid).not.toBe(reads[0].clientPid)
    }
    return { frames, reply: origin(reads[0]?.sha ?? null), received: origin(received), reads: reads.length, helperProcess,
      hostCopyUnchanged, feedback: await failure.count() > 0, downloads: downloads.length }
  } finally {
    try {await browser?.close()} finally {
      try {await scaffold?.close()} finally {await rm(world,{recursive:true,force:true})}
    }
  }
}

it.each(inputs)('reads the delivery through a real local helper ($transport, $mode)', input => {
  const binary = process.env.DSH_U47_LEAN
  if (!binary) throw new Error('Run this suite through evidence/delivery/unit47-helper-delivery/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeHelper)
}, 75000)
