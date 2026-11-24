import { execFileSync } from 'node:child_process'
import { createHash, randomBytes } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium,type Browser } from 'playwright'
import { expect,it } from 'vitest'
import { launchWebScaffold,type WebScaffold } from '../scaffold.ts'
import { newEnglishPage,REPO_ROOT } from '../support.ts'
import { seedDelivery, downloadWithCheckpoints } from './seeded-delivery.ts'

const unit=process.env.DSH_U47_DIR!
const digest=(b:Buffer)=>createHash('sha256').update(b).digest('hex')
const transports = process.env.DSH_U47_SSH2 ? ['pipe', 'ssh'] : ['pipe']
const cases = transports.flatMap(transport => ['online', 'offline'].map(mode => ({ transport, mode })))
it.each(cases)('reads the delivery through a real local helper ($transport, $mode)',async ({ transport, mode })=>{
  const world=await realpath(await mkdtemp(join(tmpdir(),'u47-')))
  let scaffold:WebScaffold|undefined,browser:Browser|undefined
  try {
    const logical=join(world,'delivery.bin'),source=join(world,'fixture-source.bin'),audit=join(world,'audit')
    const bytes=randomBytes(256*1024+1),hostCopy=Buffer.alloc(bytes.length,0x53)
    const input = {sourceHash:digest(bytes), localHash:digest(hostCopy), online:mode === 'online'}
    const expected = JSON.parse(execFileSync(join(unit,'../../../lean/properties/delivery/unit47-helper-delivery/.lake/build/bin/unit47-judge'), ['--artifact'], {
      input:JSON.stringify({id:1,input})+'\n', encoding:'utf8',
    })).output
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
    const browserInput = input
    const frames = JSON.parse(execFileSync(process.env.DSH_U47_LEAN!, ['--transfer'], {
      input: JSON.stringify({id:1,input:browserInput}) + '\n', encoding:'utf8',
    })).output
    let index = 0
    async function sample() {
      expect({downloads:downloads.length, digest:received, failed:await failure.count()>0,
        card:await card.isVisible()}).toEqual(frames[index++])
    }
    let received:string|null=null
    if (mode==='offline') {
      await writeFile(join(world,'disconnect'),'close at next byte read')
      await downloadWithCheckpoints(page, action, sample)
      await failure.first().waitFor({timeout:12000})
    } else {
      const [download]=await Promise.all([page.waitForEvent('download',{timeout:12000}),downloadWithCheckpoints(page, action, sample)])
      expect(download.suggestedFilename()).toBe('delivery.bin')
      const data=await readFile(await download.path())
      expect(data.equals(bytes)).toBe(true)
      received=digest(data)
    }
    await sample()
    expect(index).toBe(frames.length)
    expect(downloads).toEqual(mode==='online'?['delivery.bin']:[])
    expect((await readFile(logical)).equals(hostCopy)).toBe(true)
    const reads=(await readFile(audit,'utf8')).trim().split('\n').filter(Boolean).map(s=>JSON.parse(s))
    expect(reads).toHaveLength(1)
    expect(reads[0]).toMatchObject({method:'fs.readBytes',path:source})
    expect(reads[0].pid).toBeGreaterThan(0)
    expect(reads[0].pid).not.toBe(process.pid)
    if (transport === 'ssh') {
      expect(reads[0]).toMatchObject({signed: 1, commands: 1})
      expect(reads[0].clientPid).toBeGreaterThan(0)
      expect(reads[0].pid).not.toBe(reads[0].clientPid)
    }
    expect(reads[0].sha).toEqual(expected)
    expect(received).toEqual(expected)
    const trace={source:digest(bytes),hostCopy:digest(hostCopy),reply:reads[0].sha,received,reads:reads.length,feedback:await failure.count()>0}
    function judge(output:object,reason?:string){
      const reply=execFileSync(process.env.DSH_U47_LEAN!,{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply)).toMatchObject(reason?{verdict:'reject',reason}:{verdict:'accept'})
    }
    judge(trace)
    judge({...trace,received:trace.hostCopy},'download')
    judge({...trace,reads:0},'helper observation')
    judge({...trace,feedback:!trace.feedback},'browser feedback')
  } finally {
    try {await browser?.close()} finally {
      try {await scaffold?.close()} finally {await rm(world,{recursive:true,force:true})}
    }
  }
},75000)
