import { execFileSync } from 'node:child_process'
import { createHash, randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rename, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import type { IncomingMessage, ServerResponse } from 'node:http'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it, vi } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionId } from '@deepseek-ai/dsh-session'
import type { JobFollowFrame } from '@deepseek-ai/dsh-api-job-controller/types'
import { fileMediaUrl } from '@deepseek-ai/dsh-util-workspace-path'
import type {} from '@deepseek-ai/dsh-api-gateway'
import type {} from '@deepseek-ai/dsh-api-remote-access'
import type {} from '@deepseek-ai/dsh-attachment'
import type {} from '@deepseek-ai/dsh-client-connection'
import type {} from '@deepseek-ai/dsh-fs'
import type {} from '@deepseek-ai/dsh-jobs'
import type {} from '@deepseek-ai/dsh-settings'
import type {} from '@deepseek-ai/dsh-tool-present/types'
import type {} from '@deepseek-ai/dsh-workspace'
import { createViewerAccessPolicy } from '../../../../packages/experimental/liveshare/src/host/viewer-access-policy.ts'
import { createViewerReadService } from '../../../../packages/experimental/liveshare/src/host/viewer-read.ts'
import { parseViewerRequest, type ViewerRequest } from '../../../../packages/experimental/liveshare/src/viewer-channel.ts'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const wait = 20_000
const provider = 'unit25-scripted'
const model = 'unit25-model'
const actor = { providerId: 'fixture', tenantId: 'unit25', subjectId: 'reader' }
const shareId = 'unit25-share'
const relayPath = '/unit25-viewer'
const file = 'delivery.txt'
// Choose bytes before starting either implementation. The judge receives the same fixture.
const initial = '初版 ' + randomUUID() + '\n'
const replacement = '新版 ' + randomUUID() + '\n'
const jobGate = 'u25-job-release'
const jobEffect = 'u25-job-effect'
const done = 'U25_DONE'

class ScriptedModel extends LlmAdapter {
  override async listModels(route: string) { return [{ provider: route, id: model, name: model }] }
  override async resolveModel(route: string, name: string) {
    return { provider: route, id: name, name, contextWindow: 128_000 }
  }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const prompts = options.messages.filter(message => message.role === 'user')
      .flatMap(message => message.content)
      .flatMap(block => block.type === 'text' ? [block.text] : [])
    const kind = prompts.includes('U25_JOB') ? 'job' : prompts.includes('U25_PRESENT') ? 'present' : 'simple'
    const callId = brandString<ToolCallId>(`u25-${kind}`)
    if (kind !== 'simple' && !options.messages.some(message => message.role === 'tool' && message.toolCallId === callId)) {
      const name = kind === 'job' ? 'bash' : 'present'
      const args = kind === 'job' ? {
        run_in_background: true,
        description: 'Start the Unit 25 fixture job',
        command: `printf 'U25_RUN\\n'
for i in $(seq 1 600); do [ -f ${jobGate} ] && break; sleep 0.1; done
[ -f ${jobGate} ] || exit 11
printf 'once\\n' >> ${jobEffect}
printf 'U25_END\\n'`,
      } : { files: [{ path: file, description: 'Unit 25 delivery' }] }
      const argumentsJson = JSON.stringify(args)
      yield { type: 'block-start', index: 0, blockType: 'tool-call' }
      yield { type: 'tool-call-delta', index: 0, id: callId, name, argumentsDelta: argumentsJson }
      yield { type: 'block-end', index: 0, block: { type: 'tool-call', id: callId, name, arguments: argumentsJson } }
      yield { type: 'usage', usage: { inputTokens: 10, outputTokens: 5 } }
      yield { type: 'finish', reason: { kind: 'tool-calls' } }
      return
    }
    yield { type: 'block-start', index: 0, blockType: 'text' }
    yield { type: 'text-delta', index: 0, text: done }
    yield { type: 'block-end', index: 0, block: { type: 'text', text: done } }
    yield { type: 'usage', usage: { inputTokens: 10, outputTokens: 5 } }
    yield { type: 'finish', reason: { kind: 'stop' } }
  }
}

async function browserFetch(page: Page, path: string, body?: object, cache: RequestCache = 'default') {
  return page.evaluate(async ({ path, body, cache }) => {
    const res = await fetch(path, {
      cache,
      ...(body === undefined ? {} : {
        method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body),
      }),
    })
    return { status: res.status, url: res.url, body: await res.text(), cacheControl: res.headers.get('cache-control') }
  }, { path, body, cache })
}

type BrowserResponse = Awaited<ReturnType<typeof browserFetch>>

function rpcBody(method: string, request: object) {
  return { type: 'client-request', rpcId: randomUUID(), method, payload: { args: { request } } }
}

function viewerCall(viewer: Page, method: string, request: object) {
  return viewerFetch(viewer, { op: 'call', path: `/api/${method}`, body: rpcBody(method, request) })
}

function viewerFetch(viewer: Page, request: ViewerRequest) {
  return browserFetch(viewer, relayPath, request)
}

function viewerDenied(response: BrowserResponse, reason = 'viewer-not-authorized') {
  return response.status === (reason === 'stream-not-found' ? 404 : 403)
    && (JSON.parse(response.body) as { error?: string }).error === reason
}

function wireValue<T>(res: BrowserResponse): T {
  expect(res.status, res.body).toBe(200)
  const wire = JSON.parse(res.body) as { result: { ok: boolean; value?: T } }
  expect(wire.result, res.body).toMatchObject({ ok: true })
  return wire.result.value!
}

function installRelayFixture(host: WebScaffold, sessionId: SessionId) {
  const token = randomUUID()
  let admitted = true
  const ctx = host.ctx
  const sessionsFor = (id: string) => id === shareId ? [sessionId] : undefined
  const shareFor = (id: string) => id === shareId ? {
    shareId, sessionIds: [sessionId], sessionMode: 'view' as const, viewerAdmitted: true, stopped: false, allowsFork: false,
  } : undefined
  const viewerAdmitted = (id: string, candidate: typeof actor) => admitted && id === shareId
    && candidate.providerId === actor.providerId && candidate.tenantId === actor.tenantId && candidate.subjectId === actor.subjectId

  const disposePolicy = ctx.remoteAccess.registerPolicy('share-viewer', createViewerAccessPolicy({
    share: shareFor, viewerAdmitted, sourceConfined: () => false,
    forks: { find: () => undefined, listForShare: () => [], allowsPrompt: () => ({
      ok: false, code: 'fork-ceiling-uninstalled', message: 'No fork in this fixture',
    }) },
    workspaces: () => ctx.workspaceRegistry.list(),
    offeredPlugins: () => [],
  }))
  const reader = createViewerReadService({
    connection: ctx.connection, gateway: ctx.typertGateway, sharedSessionIds: sessionsFor,
    forkStateOf: shareFor, viewerStillAdmitted: viewerAdmitted,
  })
  function json(res: ServerResponse, status: number, body: unknown) {
    res.writeHead(status, { 'content-type': 'application/json' }).end(JSON.stringify(body))
  }
  const unregister = ctx.webServer.register({
    kind: 'exact', path: relayPath, auth: 'anonymous',
    async handler(req: IncomingMessage, res: ServerResponse) {
      if (!req.headers.cookie?.split(';').some(cookie => cookie.trim() === `u25-viewer=${token}`)) {
        json(res, 401, { error: 'fixture-credential-required' })
        return
      }
      if (req.method === 'GET') {
        res.writeHead(200, { 'content-type': 'text/html' }).end('<!doctype html><title>Fixture Viewer</title>')
        return
      }
      if (req.method !== 'POST') { json(res, 405, {}); return }
      let raw = ''
      for await (const part of req) raw += String(part)
      const request = parseViewerRequest(JSON.parse(raw))
      if (request === undefined) { json(res, 400, {}); return }
      try {
        const answer = await reader.answer(shareId, request, actor)
        json(res, answer.status, answer.body)
      } catch (error) {
        // The production tunnel maps a rejected reader call to this envelope.
        // Accept only the specific lifecycle cancellation exercised by this fixture.
        if (!(error instanceof Error) || error.message !== 'Viewer access ended') throw error
        json(res, 500, { error: 'viewer-read-failed' })
      }
    },
  })
  return {
    token,
    revoke() {
      admitted = false
      reader.closeViewerStreams(shareId, actor)
      ctx.remoteAccess.invalidate()
    },
    close() { unregister(); reader.close(); disposePolicy() },
  }
}

async function viewerPage(browser: Browser, host: WebScaffold, token: string) {
  const viewer = await newEnglishPage(browser)
  await viewer.context().addCookies([{ name: 'u25-viewer', value: token, url: host.baseUrl, httpOnly: true }])
  await viewer.goto(new URL(relayPath, host.baseUrl).href)
  return viewer
}

async function submit(page: Page, prompt: string) {
  const receipt = page.waitForResponse('**/api/session/prompt', { timeout: wait })
  const composer = page.locator('[data-composer-input]').first()
  await composer.fill(prompt)
  await composer.press('Enter')
  const response = await receipt
  expect(await response.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
  const request = response.request().postDataJSON() as { payload: { args: { request: { sessionId: SessionId } } } }
  return request.payload.args.request.sessionId
}

async function runScenario(prompt: string, use: (world: {
  host: WebScaffold; owner: Page; viewer: Page; sessionId: SessionId; workspace: string; revoke: () => void
}) => Promise<void>) {
  const temp = await mkdtemp(join(tmpdir(), 'dsh-unit25-'))
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let relay: ReturnType<typeof installRelayFixture> | undefined
  try {
    const overlay = join(temp, 'revocation.overlay.yml')
    await writeFile(overlay, `- id: agent-default-model
  config:
    provider: ${provider}
    model: ${model}
- id: tool-jobs
  config:
    completionDelivery: quiet
    inlineOutputBytes: 0
`)
    host = await launchWebScaffold({ extraOverlayPath: overlay })
    const ctx = host.ctx
    ctx.effect(() => ctx.llm.registerAdapter([provider], new ScriptedModel()), 'unit25 model')
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_UNIT25_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const owner = await newEnglishPage(browser)
    await owner.goto(host.authenticatedUrl)
    await connectFreshWorkspace(owner, host.workspaceCwd)
    const workspace = join(host.workspaceCwd, 'workspace')
    if (prompt === 'U25_PRESENT') await writeFile(join(workspace, file), initial)
    const settled = host.whenTurnSettled()
    void settled.catch(() => {})
    const sessionId = await submit(owner, prompt)
    expect(await settled).toBe(sessionId)
    await owner.getByText(done, { exact: true }).waitFor({ timeout: wait })
    relay = installRelayFixture(host, sessionId)
    const viewer = await viewerPage(browser, host, relay.token)
    await use({ host, owner, viewer, sessionId, workspace, revoke: relay.revoke })
  } finally {
    try { await browser?.close() } finally {
      try { relay?.close(); await host?.close() } finally { await rm(temp, { recursive: true, force: true }) }
    }
  }
}

// An smh run of the job observation (V3) runs only that case.
const observing = process.env.SMH_FLAG === '--observe'
const jobInputs = (requestedInputs() as { case: 'job' }[] | undefined) ?? [{ case: 'job' as const }]

function judge(input: string, output: object): { verdict: 'accept' | 'reject'; reason?: string } {
  const bin = process.env.DSH_UNIT25_JUDGE
  if (!bin) throw new Error('Run through evidence/isolation/unit25-revocation/run.sh')
  const fixture = { scenario: input, initial: input === 'attachment' ? tinyPng.toString('base64') : initial, replacement }
  return JSON.parse(execFileSync(bin, ['--fixture'], {
    input: JSON.stringify({ id: 1, input: fixture, output }) + '\n', encoding: 'utf8', timeout: 5000,
  }))
}

function verify(input: string, output: object) {
  const verdict = judge(input, output)
  expect(verdict, JSON.stringify({ verdict, output })).toMatchObject({ verdict: 'accept' })
}

const sessionHistoryRequest = (sessionId: SessionId) => ({ address: { kind: 'session', sessionId }, maxMessages: 20 })
const tinyPng = Buffer.from('iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAIAAACQd1PeAAAACXBIWXMAAAPoAAAD6AG1e1JrAAAADElEQVQImWNgZGIGAAAOAAeCcsnOAAAAAElFTkSuQmCC', 'base64')

function transferPlan(owner:boolean,initial:string,replacement:string,ops:string[]) {
  return JSON.parse(execFileSync(process.env.DSH_UNIT25_JUDGE!,['--web-stages'],{
    encoding:'utf8',input:JSON.stringify({id:1,input:{owner,initial,replacement,ops}})+'\n',
  })).output
}

it.skipIf(observing)('revokes both new attachment requests and a response not yet sent to the viewer', { timeout: 90_000 }, async () => {
  await runScenario('U25_SIMPLE', async ({ host, owner, viewer, sessionId, revoke }) => {
    const attachment = await host.ctx.attachments.saveImage({ data: tinyPng, mediaType: 'image/png' })
    const stages = transferPlan(false,tinyPng.toString('base64'),'', ['capture','revokeShare','finish'])
    const reference = { sessionId, attachment }
    const before = wireValue<{ data: string }>(await viewerCall(viewer, 'session/attachment', reference))
    expect(before.data).toBeTruthy()

    const entered = Promise.withResolvers<void>()
    const resume = Promise.withResolvers<void>()
    const store = host.ctx.attachments
    const read = store.readImage.bind(store)
    const spy = vi.spyOn(store, 'readImage').mockImplementationOnce(async (ref, signal) => {
      const snapshot = await read(ref, signal)
      entered.resolve()
      await resume.promise
      return snapshot
    })
    let settledRead = false
    const pending = viewerCall(viewer, 'session/attachment', reference)
    void pending.then(() => {settledRead = true},() => {settledRead = true})
    try {
      await Promise.race([entered.promise, pending.then(res => { throw new Error(res.body) })])
      expect([settledRead,before.data]).toEqual([stages[0].settled,stages[0].source])
      revoke()
      const denied = await viewerCall(viewer, 'session/attachment', reference)
      expect([settledRead,!viewerDenied(denied)]).toEqual([stages[1].settled,stages[1].viewerAllowed])
      resume.resolve()
      const refused = await pending
      const ownerResult = wireValue<{ data: string }>(await browserFetch(owner, '/api/session/attachment',
        rpcBody('session/attachment', reference)))
      expect([settledRead,refused.body.includes(before.data) ? before.data : null]).toEqual([stages[2].settled,stages[2].visible])
      expect(spy).toHaveBeenCalledTimes(2)
      verify('attachment', { initiallyGranted: before.data.length > 0, newReadDenied: viewerDenied(denied),
        pendingReadDenied: refused.status === 500 && refused.body === JSON.stringify({ error: 'viewer-read-failed' })
          && !refused.body.includes(before.data), ownerReadUnchanged: ownerResult.data === before.data })
    } finally {
      resume.resolve()
      spy.mockRestore()
    }
  })
})

function startDownload(owner: Page, path: string) {
  return (async () => {
    const card = owner.locator('[data-presented-file]').getByRole('button', {
      name: `Preview ${path} in sidebar`, exact: true,
    })
    await card.click({ button: 'right', timeout: wait })
    const result = owner.waitForEvent('download', { timeout: wait })
    void result.catch(() => {})
    await owner.getByRole('menuitem', { name: 'Download', exact: true }).click({ timeout: wait })
    const download = await result
    expect(download.suggestedFilename()).toBe(file)
    return readFile(await download.path(), 'utf8')
  })()
}

async function replaceFile(path: string) {
  await writeFile(`${path}.next`, replacement)
  await rename(`${path}.next`, path)
}

it.skipIf(observing)('keeps an already-read owner download stable when the delivered path changes', { timeout: 90_000 }, async () => {
  await runScenario('U25_PRESENT', async ({ host, owner, viewer, sessionId, workspace, revoke }) => {
    const path = join(workspace, file)
    const events = await readPersistedEvents(host, sessionId)
    expect(events.filter(event => event.type === 'deliverables/presented')).toEqual([
      expect.objectContaining({ data: expect.objectContaining({ files: [expect.objectContaining({ path })] }) }),
    ])
    wireValue(await viewerCall(viewer, 'session/events', sessionHistoryRequest(sessionId)))
    const captured = Promise.withResolvers<void>()
    const resume = Promise.withResolvers<void>()
    const fs = host.ctx.fs
    const read = fs.readBytes.bind(fs)
    const spy = vi.spyOn(fs, 'readBytes').mockImplementation(async (target, signal, maxBytes) => {
      const data = await read(target, signal, maxBytes)
      if (target.displayPath === path) { captured.resolve(); await resume.promise }
      return data
    })
    const stages = transferPlan(true,initial,replacement,['capture','revokeShare','replace','finish','readAgain'])
    let completed = false
    const pending = startDownload(owner, path)
    void pending.then(() => {completed = true},() => {completed = true})
    try {
      await Promise.race([captured.promise, pending.then(value => { throw new Error(`Download finished before gate: ${value}`) })])
      expect([completed,await readFile(path,'utf8')]).toEqual([stages[0].settled,stages[0].source])
      revoke()
      expect([completed,await readFile(path,'utf8')]).toEqual([stages[1].settled,stages[1].source])
      await replaceFile(path)
      expect([completed,await readFile(path,'utf8')]).toEqual([stages[2].settled,stages[2].source])
      const denied = await viewerCall(viewer, 'session/events', sessionHistoryRequest(sessionId))
      resume.resolve()
      const snapshot = await pending
      expect([completed,snapshot]).toEqual([stages[3].settled,stages[3].visible])
      const nextDownload = await startDownload(owner, path)
      expect(nextDownload).toBe(stages[4].visible)
      verify('snapshot', { snapshot, nextDownload, newViewerReadDenied: viewerDenied(denied) })
    } finally {
      resume.resolve()
      spy.mockRestore()
    }
  })
})

it.skipIf(observing)('compares a versioned media GET with a path replaced after its metadata lookup', { timeout: 90_000 }, async () => {
  await runScenario('U25_PRESENT', async ({ host, owner, viewer, sessionId, workspace, revoke }) => {
    const path = join(workspace, file)
    const media = fileMediaUrl(host.baseUrl, path)
    if (media === undefined) throw new Error('Missing fixture media URL')
    const contentVersion = (body: string) => 'sha256-' + createHash('sha256').update(body).digest('hex')
    const input = { requested: contentVersion(initial), file: { version: contentVersion(replacement), bytes: replacement } }
    const plan = JSON.parse(execFileSync(process.env.DSH_UNIT25_JUDGE!, ['--version'], {
      input: JSON.stringify({id: 1, input}) + '\n', encoding: 'utf8',
    })).output
    const before = await browserFetch(owner, media)
    expect(before).toMatchObject({ status: 200, body: initial })
    const oldVersion = new URL(before.url).searchParams.get('v')
    expect(oldVersion).toBeTruthy()

    const entered = Promise.withResolvers<void>()
    const resume = Promise.withResolvers<void>()
    const fs = host.ctx.fs
    const read = fs.readBytes.bind(fs)
    const spy = vi.spyOn(fs, 'readBytes').mockImplementation(async (target, signal, maxBytes) => {
      if (target.displayPath === path) { entered.resolve(); await resume.promise }
      return read(target, signal, maxBytes)
    })
    const redirects: { location?: string; cache?: string }[] = []
    owner.on('response', response => {
      if (response.url() === before.url && response.status() === 302) {
        const headers = response.headers()
        redirects.push({ location: headers.location!, cache: headers['cache-control']! })
      }
    })
    const fileStages = transferPlan(true,initial,replacement,['capture','revokeShare','replace'])
    let answered = false
    const pending = browserFetch(owner, before.url, undefined, 'no-store')
    void pending.then(() => {answered = true},() => {answered = true})
    try {
      await Promise.race([entered.promise, pending.then(res => { throw new Error(`Bytes were read before gate: ${res.status}`) })])
      expect([answered,await readFile(path,'utf8')]).toEqual([fileStages[0].settled,fileStages[0].source])
      revoke()
      expect([answered,await readFile(path,'utf8')]).toEqual([fileStages[1].settled,fileStages[1].source])
      await replaceFile(path)
      expect([answered,await readFile(path,'utf8')]).toEqual([fileStages[2].settled,fileStages[2].source])
      expect(viewerDenied(await viewerCall(viewer, 'session/events', sessionHistoryRequest(sessionId)))).toBe(true)
      resume.resolve()
      const stale = await pending
      const fresh = await browserFetch(owner, media, undefined, 'no-store')
      const freshVersion = new URL(fresh.url).searchParams.get('v')
      expect(fresh).toMatchObject({ status: 200, body: replacement })
      expect(freshVersion).toBeTruthy()
      expect(freshVersion).not.toBe(oldVersion)
      const responseVersion = new URL(stale.url).searchParams.get('v') ?? ''
      const facts = { status: stale.status, body: stale.body, oldVersion, freshVersion, responseVersion }
      if (process.env.DSH_UNIT25_EXPECT_VERSION_RACE === '1') {
        expect(stale).toMatchObject({ status: 200, url: before.url, body: replacement })
        expect(stale.cacheControl).toContain('immutable')
        expect(judge('version', facts)).toMatchObject({
          verdict: 'reject', reason: 'the old version URL served bytes from another file version',
        })
      } else {
        const hops = redirects.map(hop => new URL(hop.location!, before.url).searchParams.get('v'))
        expect([hops, [responseVersion, stale.body]]).toEqual(plan)
        expect(oldVersion).toBe(contentVersion(initial))
        expect(stale).toMatchObject({ status: 200, url: fresh.url, body: replacement })
        expect(responseVersion).toBe(contentVersion(stale.body))
        expect(redirects).toHaveLength(1)
        expect(redirects[0]?.cache).toBe('private, no-store')
        expect(new URL(redirects[0]!.location!, before.url).href).toBe(fresh.url)
        verify('version', facts)
      }
    } finally {
      resume.resolve()
      spy.mockRestore()
    }
  })
})

async function viewerJobFrames(viewer: Page, id: number, expectedOutput: string) {
  const frames: JobFollowFrame[] = []
  for (let attempt = 0; attempt < 8; attempt += 1) {
    const reply = await viewerFetch(viewer, { op: 'stream-next', id })
    expect(reply.status, reply.body).toBe(200)
    const { values, value } = JSON.parse(reply.body) as { values?: JobFollowFrame[]; value?: JobFollowFrame }
    frames.push(...(values ?? (value === undefined ? [] : [value])))
    if (jobOutput(frames).includes(expectedOutput)) return frames
  }
  throw new Error('Viewer did not receive the expected output from the running job')
}

function jobOutput(frames: readonly JobFollowFrame[]) {
  return frames.filter(frame => frame.type === 'output')
    .flatMap(frame => frame.chunks.flatMap(chunk => chunk.text.match(/U25_(?:RUN|END)/gu) ?? []))
}

function ownerJobFrames(page: Page, request: object): Promise<JobFollowFrame[]> {
  return page.evaluate(({ request, wait, streamId }) => new Promise<JobFollowFrame[]>((resolve, reject) => {
    const url = new URL('/api/remote.mux', location.href)
    url.protocol = url.protocol === 'https:' ? 'wss:' : 'ws:'
    const socket = new WebSocket(url)
    const frames: JobFollowFrame[] = []
    const watchdog = setTimeout(() => { socket.close(); reject(new Error('Job status timed out')) }, wait)
    socket.addEventListener('open', () => socket.send(JSON.stringify({
      type: 'open', streamId, endpoint: 'job/follow', payload: { args: { request } },
    })))
    socket.addEventListener('message', ({ data }) => {
      const frame = JSON.parse(String(data))
      if (frame.streamId !== streamId) return
      if (frame.type === 'item') frames.push(frame.value)
      if (frame.type === 'end' || frame.type === 'error') {
        clearTimeout(watchdog)
        socket.close()
        if (frame.type === 'end') resolve(frames)
        else reject(new Error(JSON.stringify(frame.error)))
      }
    })
    socket.addEventListener('error', () => {
      clearTimeout(watchdog)
      reject(new Error('Job WebSocket failed'))
    }, { once: true })
  }), { request, wait, streamId: randomUUID() })
}

/** Cuts off viewer job output while the same owner Bash job continues (V2 V3). */
async function observeJob() {
  let observation: object | undefined
  await runScenario('U25_JOB', async ({ host, owner, viewer, sessionId, workspace, revoke }) => {
    const running = host.ctx.jobs.list(sessionId).filter(job => job.owner === sessionId)
    expect(running).toHaveLength(1)
    const job = running[0]!
    expect(job.status).toBe('running')
    const stages: object[] = []
    const request = { sessionId, jobId: job.id }
    const open = (id: number) => viewerFetch(viewer, { op: 'stream-open', id, endpoint: 'job/follow',
      payload: { args: { request } } })
    const opened = await open(1)
    expect(opened).toMatchObject({ status: 200 })
    expect(JSON.parse(opened.body)).toEqual({ opened: true })
    const before = await viewerJobFrames(viewer, 1, 'U25_RUN')
    expect(before[0]).toMatchObject({ type: 'opened', job: { id: job.id, owner: sessionId, status: 'running' } })
    const openedJob = before.find(frame => frame.type === 'opened')!.job
    stages.push({ sameJob: openedJob.id === job.id, status: openedJob.status, output: jobOutput(before),
      viewer: opened.status === 200 })
    try {
      revoke()
      const old = await viewerFetch(viewer, { op: 'stream-next', id: 1 })
      const newStream = await open(2)
      const active = host.ctx.jobs.get(job.id,sessionId)
      const text = host.ctx.jobs.readAt(job.id,0,sessionId).chunks.map(c => c.text).join('')
      stages.push({ sameJob: active.id === job.id, status: active.status, output: text.match(/U25_(?:RUN|END)/gu) ?? [],
        viewer: !viewerDenied(newStream) })
      await writeFile(join(workspace, jobGate), '')
      const final = await ownerJobFrames(owner, request)
      const status = final.find(frame => frame.type === 'status')
      expect(status?.job.owner).toBe(sessionId)
      const marker = await readFile(join(workspace, jobEffect), 'utf8')
      stages.push({ sameJob: status?.job.id === job.id, status: status?.job.status, output: jobOutput(final),
        viewer: !viewerDenied(newStream) })
      observation = {
        stages, viewerBefore: jobOutput(before),
        oldStreamDenied: viewerDenied(old, 'stream-not-found'), newStreamDenied: viewerDenied(newStream),
        ownerFinalStatus: status?.job.status, ownerOutput: jobOutput(final), sameFinalJob: status?.job.id === job.id,
        exitCode: status?.job.exitCode, effects: marker.trimEnd().split('\n').filter(line => line === 'once').length,
      }
    } finally {
      await writeFile(join(workspace, jobGate), '')
    }
  })
  return observation!
}

it.each(jobInputs)('cuts off viewer job output while the same owner Bash job continues', { timeout: 90_000 }, input => {
  const binary = process.env.DSH_UNIT25_JUDGE
  if (!binary) throw new Error('Run through evidence/isolation/unit25-revocation/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeJob)
})
