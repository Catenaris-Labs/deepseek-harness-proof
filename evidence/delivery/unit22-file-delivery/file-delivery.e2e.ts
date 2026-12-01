import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, unlink, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { basename, join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import type { WorkspaceCreateValue } from '@deepseek-ai/dsh-api-workspace-controller/types'
import type {} from '@deepseek-ai/dsh-tool-present/types'
import type {} from '@deepseek-ai/dsh-workspace-changes'
import { expandTurnProcesses, newEnglishPage, revealNavigationDrawer } from '../support.ts'
import { authenticate, launchWebHost, physicalLog, type RealHost } from './web-host.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const wait = 20_000
const plans = {
  A1: { file: 'report.txt', description: 'A first delivery', bytes: 'A original bytes\n' },
  A2: { file: 'second.txt', description: 'A second delivery', bytes: 'A second bytes\n' },
  A3: { file: 'missing.txt', description: 'Missing fixture', bytes: null },
  B1: { file: 'report.txt', description: 'B first delivery', bytes: 'B original bytes\n' },
  OFF: { file: 'existing.txt', description: 'Unavailable tool fixture', bytes: null },
} as const
type Plan = keyof typeof plans
type Content = { type: string; text?: string; tool_use_id?: string }
type Session = { id: string; label: 'A' | 'B'; folder: string; workspaceId: string }
type File = { path: string; description: string }

const prompt = (plan: Plan) => `U22_PROMPT_${plan}`
const answer = (plan: Plan) => `U22_FINISHED_${plan}`
const presentId = (plan: Plan) => `u22-present-${plan}`
const writeId = (plan: Plan) => `u22-write-${plan}`

function sse(...events: object[]): string {
  return events.map(event => `data: ${JSON.stringify(event)}\n\n`).join('')
}

function reply(block: { type: 'text'; text: string } | { type: 'tool_use'; id: string; name: string }, args?: object) {
  return sse(
    { type: 'message_start', message: { id: 'unit22-provider', usage: { input_tokens: 22, output_tokens: 0 } } },
    { type: 'content_block_start', index: 0, content_block: block.type === 'text' ? block : { ...block, input: {} } },
    ...(args === undefined ? [] : [{ type: 'content_block_delta', index: 0, delta: {
      type: 'input_json_delta', partial_json: JSON.stringify(args),
    } }]),
    { type: 'content_block_stop', index: 0 },
    { type: 'message_delta', delta: { stop_reason: block.type === 'text' ? 'end_turn' : 'tool_use' }, usage: { output_tokens: 5 } },
    { type: 'message_stop' },
  )
}

async function provider(onOffer?: (advertised: boolean) => void) {
  const requests: { plan: Plan; advertised: boolean; generation: number }[] = []
  const errors: string[] = []
  let generation = 0
  const server = createServer(async (request, response) => {
    try {
      if (request.method !== 'POST' || !request.url?.endsWith('/messages')) {
        response.writeHead(404).end()
        return
      }
      let body = ''
      for await (const part of request) body += String(part)
      const parsed = JSON.parse(body) as { tools?: { name: string }[]; messages?: { role: string; content: Content[] }[] }
      const blocks = parsed.messages?.filter(message => message.role === 'user').flatMap(message => message.content) ?? []
      const user = blocks.findLast(block => block.type === 'text' && block.text?.startsWith('U22_PROMPT_'))?.text
      const plan = (Object.keys(plans) as Plan[]).find(key => user === prompt(key))
      response.writeHead(200, { 'content-type': 'text/event-stream' })
      if (!parsed.tools?.some(tool => tool.name === 'write')) {
        response.end(reply({ type: 'text', text: 'Fixture session' }))
        return
      }
      if (plan === undefined) throw new Error('A main request contained no delivery fixture prompt')
      const advertised = parsed.tools.some(tool => tool.name === 'present')
      onOffer?.(advertised)
      requests.push({ plan, advertised, generation })
      const { file, description, bytes } = plans[plan]
      const seenResult = (id: string) => blocks.some(block => block.type === 'tool_result' && block.tool_use_id === id)
      if (seenResult(presentId(plan))) {
        response.end(reply({ type: 'text', text: answer(plan) }))
      } else if (bytes !== null && !seenResult(writeId(plan))) {
        response.end(reply({ type: 'tool_use', id: writeId(plan), name: 'write' }, { file_path: file, content: bytes }))
      } else {
        response.end(reply({ type: 'tool_use', id: presentId(plan), name: 'present' }, { files: [{ path: file, description }] }))
      }
    } catch (error) {
      errors.push(String(error))
      response.destroy()
    }
  })
  await new Promise<void>((resolve, reject) => {
    server.once('error', reject)
    server.listen(0, '127.0.0.1', resolve)
  })
  const address = server.address()
  if (typeof address !== 'object' || address === null) throw new Error('The fixture provider did not bind')
  return {
    url: `http://127.0.0.1:${address.port}`, requests, errors,
    useGeneration(next: number) { generation = next },
    async close() {
      const done = new Promise<void>((resolve, reject) => server.close(error => error ? reject(error) : resolve()))
      server.closeAllConnections()
      await done
    },
  }
}

async function world(disabled = false, onOffer?: (advertised: boolean) => void) {
  const root = await realpath(await mkdtemp(join(tmpdir(), 'dsh-unit22-delivery-')))
  const persistence = join(root, 'sessions')
  const overlay = join(root, 'delivery.overlay.yml')
  const llm = await provider(onOffer)
  let browser: Browser | undefined
  const hosts: RealHost[] = []
  try {
    const hook = process.env.DSH_UNIT22_FIXTURE
    if (hook === undefined) throw new Error('Run this suite through evidence/delivery/unit22-file-delivery/run.sh')
    await copyFile(hook, join(root, 'flush-observer.mjs'))
    await writeFile(overlay, `- id: session-persistence-jsonl
  config:
    root: ${JSON.stringify(persistence)}
    compression: none
- id: session-log-deepseek
  config:
    enabled: false
- id: session-title-llm
  disabled: true
- id: session-controller
  config:
    nativeOpen: true
- id: workspace-controller
  config:
    documentsDirectory: ${JSON.stringify(join(root, 'Documents'))}
- insert:
    - id: unit22-flush-observer
      name: ./flush-observer.mjs
` + (disabled ? `- id: preset-standard
  config:
    id: standard
    plugins:
      - id: tool-fs
        name: '@deepseek-ai/dsh-tool-fs'
` : ''))
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_FILE_DELIVERY_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    const chromiumBrowser = browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    async function boot(generation: number) {
      llm.useGeneration(generation)
      const host = launchWebHost(root, llm.url, overlay, { DSH_UNIT21_CHECKPOINT: 'none' })
      hosts.push(host)
      const url = await host.ready
      const rpc = await authenticate(url)
      const page = await newEnglishPage(chromiumBrowser)
      await page.goto(url)
      await page.waitForSelector('[class*="frame"]', { timeout: wait })
      if (generation === 1) {
        const notice = page.getByRole('dialog', { name: 'Preview Notice' })
        await notice.getByRole('button', { name: 'Continue', exact: true }).click({ timeout: wait })
        await notice.waitFor({ state: 'detached', timeout: wait })
      }
      async function create(label: Session['label']): Promise<Session> {
        const folder = join(root, `workspace-${label}`)
        await mkdir(folder)
        const { workspace } = await rpc<WorkspaceCreateValue>('workspace/create', { path: folder })
        expect(workspace.path).toBe(folder)
        const { sessionId } = await rpc<{ sessionId: string }>('session/create', { workspaceId: workspace.workspaceId })
        return { id: sessionId, label, folder, workspaceId: workspace.workspaceId }
      }
      async function select(session: Session) {
        await revealNavigationDrawer(page, 'en')
        const workspace = page.locator(`[data-row-key="workspace:${session.workspaceId}"]`)
        await workspace.waitFor({ timeout: wait })
        if (await workspace.getAttribute('aria-expanded') !== 'true') await workspace.click()
        const row = page.locator(`[data-row-key="session:${session.id}"]`)
        await row.click({ timeout: wait })
        await expect.poll(() => row.getAttribute('aria-selected'), { timeout: wait }).toBe('true')
      }
      async function submit(session: Session, plan: Plan) {
        const queued = await rpc<{ accepted: boolean }>('session/prompt', {
          sessionId: session.id, requestId: randomUUID(), mode: 'queue',
          content: [{ type: 'text', text: prompt(plan) }],
        })
        expect(queued.accepted).toBe(true)
        await select(session)
        await page.getByText(answer(plan), { exact: true }).waitFor({ timeout: wait })
        await expect.poll(async () => (await rpc<{ running: boolean }>('session/state', { sessionId: session.id })).running,
          { timeout: wait }).toBe(false)
        await host.flush(session.id)
        return physicalLog(persistence, session.id)
      }
      return { host, url, page, create, select, submit }
    }
    return { llm, persistence, boot, close: async () => {
      try { await chromiumBrowser.close() } finally {
        try { await Promise.all(hosts.map(host => host.close())) } finally {
          try { await llm.close() } finally { await rm(root, { recursive: true, force: true }) }
        }
      }
    } }
  } catch (error) {
    try { await browser?.close() } finally {
      try { await llm.close() } finally { await rm(root, { recursive: true, force: true }) }
    }
    throw error
  }
}

function declarations(session: Session, events: SessionEvent[]) {
  return events.flatMap(event => event.type === 'deliverables/presented' ? [{
    owner: { session: session.label, turn: event.data.turn },
    callId: event.data.callId,
    files: event.data.files.map(file => {
      expect(file.path).toBe(join(session.folder, basename(file.path)))
      return { path: basename(file.path), description: file.description }
    }),
  }] : [])
}

function turn(page: Page, number: number) { return page.locator(`[data-turn-tail="${number}"]`) }

async function cards(page: Page, number: number, count: number): Promise<File[]> {
  const tail = turn(page, number)
  await tail.waitFor({ timeout: wait })
  const elements = tail.locator('[data-presented-file]')
  await expect.poll(() => elements.count(), { timeout: wait }).toBe(count)
  return elements.evaluateAll(items => items.map(item => {
    const path = item.querySelector('button[title]')?.getAttribute('title') ?? ''
    const description = item.querySelector('[data-presented-description] span')?.textContent ?? ''
    return { path: path.split('/').at(-1) ?? '', description }
  }))
}

function card(page: Page, number: number, session: Session, file: string) {
  return turn(page, number).locator('[data-presented-file]').filter({
    has: page.getByRole('button', { name: `Preview ${join(session.folder, file)} in sidebar`, exact: true }),
  })
}

async function preview(page: Page, number: number, session: Session, file: string) {
  await card(page, number, session, file).getByRole('button', { name: /^Preview /u }).click({ timeout: wait })
}

async function download(page: Page, number: number, session: Session, file: string) {
  await card(page, number, session, file).getByRole('button', { name: /^Preview /u }).click({ button: 'right', timeout: wait })
  const downloadEvent = page.waitForEvent('download', { timeout: wait })
  void downloadEvent.catch(() => {})
  await page.getByRole('menuitem', { name: 'Download', exact: true }).click({ timeout: wait })
  const saved = await downloadEvent
  expect(saved.suggestedFilename()).toBe(file)
  return readFile(await saved.path(), 'utf8')
}

async function toolError(page: Page, log: SessionEvent[], plan: Plan) {
  const row = page.locator(`[data-chat-call-id="${presentId(plan)}"] [data-state="error"]`)
  if (!(await row.isVisible())) await expandTurnProcesses(page)
  await row.waitFor({ timeout: wait })
  const result = log.filter(event => event.type === 'tool/result').filter(event => event.data.message.toolCallId === presentId(plan))
  expect(result).toHaveLength(1)
  expect(result[0]?.data.message.isError).toBe(true)
  return { code: result[0]?.data.error?.code, shown: await row.isVisible() }
}

type Case = 'delivery' | 'disabled'
// smh may ask for one case; the observation is compared by smh.
const inputs = (requestedInputs() as { case: Case }[] | undefined) ?? [{ case: 'delivery' }, { case: 'disabled' }]

/** Opens and downloads the owning file, reports failures, and restores only durable deliveries. */
async function observeDelivery() {
  const script = (['A1','A2','A3','B1'] as const).map(key => ({
    owner: {session:key[0],turn:Number(key[1])}, callId:presentId(key),
    file:{path:plans[key].file,description:plans[key].description}, available:plans[key].bytes !== null,
  }))
  const predicted = JSON.parse(execFileSync(process.env.DSH_UNIT22_JUDGE!, ['--cards'], {
    encoding:'utf8', input:JSON.stringify({id:1,input:script})+'\n',
  })).output
  const fixture = await world()
  try {
    const first = await fixture.boot(1)
    const { page } = first
    const a = await first.create('A')
    const b = await first.create('B')
    const a1 = await first.submit(a, 'A1')
    const stages = JSON.parse(execFileSync(process.env.DSH_UNIT22_JUDGE!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:plans.A1.file})+'\n',
    })).output
    const changed = a1.find(event => event.type === 'workspace/changes')
    if (changed === undefined) throw new Error('The live file change had no announcement')
    expect(changed.data).toEqual({ turn: 1 })
    const summary = (url: string) => new URL(`/api/changes.summary?sessionId=${a.id}&seq=${changed.seq}`, url).href
    const liveSummary = await page.request.get(summary(first.url))
    expect(liveSummary.ok()).toBe(true)
    const liveChanges = ((await liveSummary.json()) as { files: { path: string }[] }).files.map(file => file.path)
    await turn(page, 1).locator('[data-changed-files]').waitFor({ timeout: wait })

    expect({announced:a1.some(e => e.type === 'workspace/changes'), status:liveSummary.status(),
      cards:await page.locator('[data-changed-files]').count()}).toEqual(stages.shift())
    await first.submit(a, 'A2')
    const aLog = await first.submit(a, 'A3')
    const firstCards = await cards(page, 1, 1)
    const secondCards = await cards(page, 2, 1)
    const failedCards = await cards(page, 3, 0)
    const missingError = await toolError(page, aLog, 'A3')
    expect(missingError.shown).toBe(true)
    expect(await readFile(join(a.folder, 'report.txt'), 'utf8')).toBe(plans.A1.bytes)
    await writeFile(join(a.folder, 'report.txt'), 'A current bytes\n')
    const read = (owner:string, path:string) => JSON.parse(execFileSync(process.env.DSH_UNIT22_JUDGE!, ['--read'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:{owner,path,sources:[
        [['A',plans.A1.file],'A current bytes\n'],[['B',plans.B1.file],plans.B1.bytes],
      ]}})+'\n',
    })).output
    await preview(page, 1, a, 'report.txt')
    const shown = page.locator('[data-document-preview]').getByText('A current bytes', { exact: true })
    await shown.waitFor({ timeout: wait })
    const opened = await shown.innerText()
    const downloaded = await download(page, 1, a, 'report.txt')
    expect([opened,downloaded]).toEqual([read('A','report.txt'),read('A','report.txt')])

    await unlink(join(a.folder, 'second.txt'))
    const secondDeclaration = aLog.find(event => event.type === 'deliverables/presented' && event.data.callId === presentId('A2'))
    if (secondDeclaration === undefined) throw new Error('No declaration for the deleted file')
    const missingOpen = await page.request.post(new URL(`/api/present.open?sessionId=${a.id}&seq=${secondDeclaration.seq}&index=0`, first.url).href)
    await preview(page, 2, a, 'second.txt')
    const missingMessage = page.getByText('File not found. It may have been moved or deleted.', { exact: true })
    await missingMessage.waitFor({ timeout: wait })
    const missingOpenReported = await missingMessage.isVisible()
    expect(missingOpenReported).toBe(read('A','second.txt') === null)
    await card(page, 2, a, 'second.txt').getByRole('button', { name: /^Preview /u }).click({ button: 'right' })
    const missingDownload = page.getByRole('menuitem', { name: 'Download', exact: true })
    await expect.poll(() => missingDownload.isDisabled(), { timeout: wait }).toBe(true)
    const missingDownloadDisabled = await missingDownload.isDisabled()
    await page.keyboard.press('Escape')

    const bLog = await first.submit(b, 'B1')
    const otherCards = await cards(page, 1, 1)
    expect([firstCards,secondCards,failedCards,otherCards]).toEqual(predicted)
    expect(await page.locator('[data-presented-file]').count()).toBe(1)
    const otherDownloaded = await download(page, 1, b, 'report.txt')
    expect(otherDownloaded).toBe(read('B','report.txt'))
    await first.host.crash()

    const cold = await fixture.boot(2)
    expect(cold.host.pid).not.toBe(first.host.pid)
    await cold.select(a)
    await cold.page.getByText(answer('A3'), { exact: true }).waitFor({ timeout: wait })
    const coldFirstCards = await cards(cold.page, 1, 1)
    const coldSecondCards = await cards(cold.page, 2, 1)
    const coldDownloaded = await download(cold.page, 1, a, 'report.txt')
    expect(coldDownloaded).toBe(read('A','report.txt'))
    await preview(cold.page, 2, a, 'second.txt')
    const coldMissing = cold.page.getByText('File not found. It may have been moved or deleted.', { exact: true })
    await coldMissing.waitFor({ timeout: wait })
    const coldMissingReported = await coldMissing.isVisible()
    const coldSummary = await cold.page.request.get(summary(cold.url))
    const coldChangeCardCount = await cold.page.locator('[data-changed-files]').count()
    await cold.select(b)
    await cold.page.getByText(answer('B1'), { exact: true }).waitFor({ timeout: wait })
    const coldOtherCards = await cards(cold.page, 1, 1)
    expect(await cold.page.locator('[data-presented-file]').count()).toBe(1)
    expect([coldFirstCards,coldSecondCards,coldOtherCards]).toEqual([predicted[0],predicted[1],predicted[3]])
    const [coldA, coldB] = await Promise.all([
      physicalLog(fixture.persistence, a.id), physicalLog(fixture.persistence, b.id),
    ])
    expect({announced:coldA.some(e => e.type === 'workspace/changes' && e.seq === changed.seq),
      status:coldSummary.status(),cards:coldChangeCardCount}).toEqual(stages.shift())
    for (const [original, restored] of [[aLog, coldA], [bLog, coldB]] as const) {
      expect(restored.slice(0, original.length)).toEqual(original)
      const adoption = restored.slice(original.length).map(event => event.type)
      expect(adoption.length).toBeLessThanOrEqual(1)
      expect(adoption.every(type => type === 'session/end-seed')).toBe(true)
    }
    await cold.host.crash()
    const again = await fixture.boot(3)
    expect(again.host.pid).not.toBe(cold.host.pid)
    await again.select(a)
    expect(await cards(again.page, 1, 1)).toEqual(predicted[0])
    expect(await cards(again.page, 2, 1)).toEqual(predicted[1])
    expect(await cards(again.page, 3, 0)).toEqual(predicted[2])
    expect(await download(again.page, 1, a, 'report.txt')).toBe(read('A', 'report.txt'))
    const afterA = await physicalLog(fixture.persistence, a.id)
    expect(declarations(a, afterA)).toEqual(declarations(a, aLog))
    const summaryAgain = await again.page.request.get(summary(again.url))
    expect({ announced: afterA.some(e => e.type === 'workspace/changes' && e.seq === changed.seq),
      status: summaryAgain.status(), cards: await again.page.locator('[data-changed-files]').count() }).toEqual(stages.shift())
    expect(stages).toHaveLength(0)
    await again.select(b)
    expect(await cards(again.page, 1, 1)).toEqual(predicted[3])
    expect(declarations(b, await physicalLog(fixture.persistence, b.id))).toEqual(declarations(b, bLog))
    expect(fixture.llm.requests.filter(request => request.generation >= 2)).toHaveLength(0)
    expect(fixture.llm.errors).toEqual([])
    expect(fixture.llm.requests.every(request => request.advertised)).toBe(true)
    return {
      declarations: [...declarations(a, aLog), ...declarations(b, bLog)],
      coldDeclarations: [...declarations(a, coldA), ...declarations(b, coldB)],
      firstCards, secondCards, otherCards, failedCards, coldFirstCards, coldSecondCards, coldOtherCards,
      opened, downloaded, otherDownloaded, coldDownloaded, missingOpenStatus: missingOpen.status(),
      missingOpenReported, missingDownloadDisabled, coldMissingReported,
      missingToolError: missingError.code, liveChanges,
      coldSummaryStatus: coldSummary.status(), coldChangeCardCount,
      announcementPreserved: coldA.some(event => event.type === 'workspace/changes' && event.seq === changed.seq),
      coldModelRequests: fixture.llm.requests.filter(request => request.generation === 2).length,
    }
  } finally {
    await fixture.close()
  }
}

/** Shows a tool failure and no file card when the present plugin is absent. */
async function observeDisabled() {
  const prediction = JSON.parse(execFileSync(process.env.DSH_UNIT22_JUDGE!, ['--present'], {
    encoding: 'utf8', input: JSON.stringify({id: 1, input: {installed: false, sourcePresent: true,
      file: {path: plans.OFF.file, description: plans.OFF.description}}}) + '\n',
  })).output
  const fixture = await world(true, advertised => expect(advertised).toBe(prediction.advertised))
  try {
    const first = await fixture.boot(1)
    const a = await first.create('A')
    await writeFile(join(a.folder, plans.OFF.file), 'A readable file without a presentation tool\n')
    const log = await first.submit(a, 'OFF')
    const failure = await toolError(first.page, log, 'OFF')
    expect(fixture.llm.requests.some(request => request.plan === 'OFF')).toBe(true)
    expect(fixture.llm.errors).toEqual([])
    expect(failure).toEqual({code: prediction.error, shown: prediction.error !== null})
    expect(declarations(a, log)).toHaveLength(prediction.declarations)
    const displayed = await cards(first.page, 1, 0)
    expect(displayed).toEqual(prediction.cards)
    return {
      advertised: fixture.llm.requests.some(request => request.advertised),
      toolError: failure.code, failureShown: failure.shown, declarations: declarations(a, log),
      cards: displayed,
    }
  } finally {
    await fixture.close()
  }
}

it.each(inputs)('File delivery $case', input => {
  const binary = process.env.DSH_UNIT22_JUDGE
  if (binary === undefined) throw new Error('Missing Unit 22 Lean judge')
  return compareInputs(pathToFileURL(binary), '--observe', [input],
    ({ case: name }) => name === 'delivery' ? observeDelivery() : observeDisabled())
}, 130_000)
