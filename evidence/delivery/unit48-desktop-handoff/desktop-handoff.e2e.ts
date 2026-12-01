import { execFileSync } from 'node:child_process'
import { createHash,randomBytes,randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdir,mkdtemp,readFile,realpath,rm,writeFile } from 'node:fs/promises'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium,type Browser } from 'playwright'
import { expect,it } from 'vitest'
import { launchWebScaffold,readPersistedEvents,type WebScaffold } from '../scaffold.ts'
import { newEnglishPage } from '../support.ts'
import { seedDelivery } from './seeded-delivery.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const unit=process.env.DSH_U48_DIR!
const register='/System/Library/Frameworks/CoreServices.framework/Frameworks/LaunchServices.framework/Support/lsregister'
const sha=(b:Buffer)=>createHash('sha256').update(b).digest('hex')
// smh observes the one macOS hand-off case; paths and contents are reported as `target` or `other`.
const inputs = (requestedInputs() as { platform: string }[] | undefined) ?? [{ platform: 'darwin' }]
const observing = process.env.SMH_MODE !== undefined || process.env.SMH_FLAG === '--observe'

async function observeHandoff() {
  // Launch Services does not offer applications that live under the system temporary
  // directory, where a staged copy of this unit runs; the fixture app lives in the user cache.
  const fixtures=join(homedir(),'Library/Caches/deepseek-harness-proof/unit48')
  await mkdir(fixtures,{recursive:true})
  const world=await realpath(await mkdtemp(join(fixtures,'handoff-fixture-')))
  const app=join(world,'Unit 48 Receiver.app')
  let registered=false, browser:Browser|undefined, host:WebScaffold|undefined
  try {
    const suffix=randomUUID().replaceAll('-','')
    const extension='u48'+suffix, type='org.veriinfra.fixture.'+extension
    const binary=join(app,'Contents/MacOS')
    await mkdir(binary,{recursive:true})
    execFileSync('clang',['-fobjc-arc','-framework','AppKit',join(unit,'Receiver.m'),'-o',join(binary,'Receiver')],{timeout:30000})
    const info={CFBundleIdentifier:type+'.receiver',CFBundleExecutable:'Receiver',CFBundlePackageType:'APPL',
      CFBundleName:'Unit 48 Receiver',CFBundleVersion:'1',LSUIElement:true,FixtureExtension:extension,
      UTExportedTypeDeclarations:[{UTTypeIdentifier:type,UTTypeConformsTo:['public.data','public.content'],UTTypeTagSpecification:{'public.filename-extension':[extension]}}],
      CFBundleDocumentTypes:[{CFBundleTypeName:'Unit 48 test document',CFBundleTypeRole:'Viewer',CFBundleTypeExtensions:[extension],LSHandlerRank:'Owner',LSItemContentTypes:[type]}]}
    const plist=join(app,'Contents/Info.plist')
    await writeFile(plist,JSON.stringify(info))
    execFileSync('plutil',['-convert','xml1',plist])
    execFileSync('codesign',['--sign','-','--force',app])
    execFileSync(register,['-f',app])
    registered=true
    const target=join(world,'delivery.'+extension), bytes=randomBytes(16385)
    const other = join(world,'other.'+extension), otherBytes = randomBytes(137)
    const input = {files:[[target,sha(bytes)],[other,sha(otherBytes)]], slots:[2,1,0]}
    const label = (path: string, hash: string) => [path === target ? 'target' : path === other ? 'other' : 'unknown',
      hash === sha(bytes) ? 'target' : hash === sha(otherBytes) ? 'other' : 'unknown']
    const targetReceipts: boolean[] = []
    await Promise.all([writeFile(target,bytes),writeFile(other,otherBytes)])
    const overlay=join(world,'overlay.yml')
    await writeFile(overlay,'- id: session-controller\n  config:\n    nativeOpen: true\n')
    host=await launchWebScaffold({extraOverlayPath:overlay})
    const id=await seedDelivery(host,'desktop-handoff',[target,other])
    const stored=await readPersistedEvents(host,id)
    const event=stored.find(e=>e.type==='deliverables/presented')!
    const chrome='/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser=await chromium.launch(existsSync(chrome)?{executablePath:chrome}:{})
    const page=await newEnglishPage(browser)
    await page.goto(host.authenticatedUrl)
    await page.locator('[role="treeitem"]').first().click()
    await page.locator('[role="treeitem"]').nth(1).click()
    await page.locator('[data-presented-file]').getByText('delivery.'+extension,{exact:true}).waitFor()
    const url=new URL('/api/present.open',host.authenticatedUrl)
    url.search=new URLSearchParams({sessionId:id,seq:String(event.seq),index:'0'}).toString()
    let handlers:{id:string}[]=[]
    await expect.poll(async()=>{
      const listed=await page.request.get(url.href)
      expect(listed.status()).toBe(200)
      handlers=await listed.json()
      return handlers.some(h=>h.id===app)
    },{timeout:12000}).toBe(true)
    const handler=handlers.find(h=>h.id===app)!
    url.searchParams.set('application',handler.id)
    url.searchParams.set('index',String(input.slots[0]))
    const missing=(await page.request.post(url.href)).status()
    targetReceipts.push(existsSync(join(world,'receipt')))
    url.searchParams.set('index',String(input.slots[1]))
    const otherOpened = (await page.request.post(url.href)).status()
    const sideReceipt = join(world,'other-receipt')
    await expect.poll(() => existsSync(sideReceipt), {timeout:12000}).toBe(true)
    const delivered = JSON.parse(await readFile(sideReceipt,'utf8'))
    const otherReceipt = label(delivered.path,sha(Buffer.from(delivered.data,'base64')))
    targetReceipts.push(existsSync(join(world,'receipt')))
    url.searchParams.set('index',String(input.slots[2]))
    const opened=(await page.request.post(url.href)).status()
    await expect.poll(()=>existsSync(join(world,'receipt')),{timeout:12000}).toBe(true)
    const receipt=JSON.parse(await readFile(join(world,'receipt'),'utf8'))
    targetReceipts.push(existsSync(join(world,'receipt')))
    const receivedBytes=Buffer.from(receipt.data,'base64')
    const observation = {
      offers: [[missing,null],[otherOpened,otherReceipt],[opened,label(receipt.path,sha(receivedBytes))]],
      targetReceipts, handlerListed: !!handler, receiverProcess: receipt.pid > 0 && receipt.pid !== process.pid,
    }
    if (observing) return observation
    const trace={target,received:receipt.path,sentHash:sha(bytes),receivedHash:sha(receivedBytes),opened,missing,handlerListed:!!handler}
    function judge(output:object,reason?:string) {
      const reply=execFileSync(process.env.DSH_U48_LEAN!,{encoding:'utf8',input:JSON.stringify({id:1,input:'darwin',output})+'\n'})
      expect(JSON.parse(reply)).toMatchObject(reason?{verdict:'reject',reason}:{verdict:'accept'})
    }
    judge(trace)
    judge({...trace,missing:204},'admission')
    judge({...trace,received:'other'},'receiver path')
    judge({...trace,receivedHash:''},'receiver bytes')
    return observation
  } finally {
    try {await browser?.close()} finally {
      try {await host?.close()} finally {
        try {if(registered) execFileSync(register,['-u',app])} finally {await rm(world,{recursive:true,force:true})}
      }
    }
  }
}

it.skipIf(process.platform!=='darwin').each(inputs)('hands the declared bytes to a real macOS document application', input => {
  const binary = process.env.DSH_U48_LEAN
  if (!binary) throw new Error('Run this suite through evidence/delivery/unit48-desktop-handoff/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeHandoff)
}, 90000)
