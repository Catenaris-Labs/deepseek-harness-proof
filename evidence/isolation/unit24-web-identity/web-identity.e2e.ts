import { execFileSync } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page, type Route } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import { fileMediaUrl } from '@deepseek-ai/dsh-util-workspace-path'
import type {} from '@deepseek-ai/dsh-api-remote-access'
import type {} from '@deepseek-ai/dsh-client-connection'
import type {} from '@deepseek-ai/dsh-settings'
import type {} from '@deepseek-ai/dsh-tool-present/types'
import type {} from '@deepseek-ai/dsh-user-approval'
import type {} from '@deepseek-ai/dsh-workspace'
import { createViewerAccessPolicy } from '../../../../packages/experimental/liveshare/src/host/viewer-access-policy.ts'
import { shareViewerPrincipal } from '../../../../packages/experimental/liveshare/src/host/viewer-principal.ts'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'

const wait = 20_000
const provider = 'unit24-scripted'
const model = 'unit24-fixture-model'
const actor = { providerId: 'test', tenantId: 'unit24', subjectId: 'reader' }
const shareId = 'unit24-share'
const fixtureCookie = 'unit24-viewer'
const reason = 'Approve the Unit 24 marker'
const markerFile = 'approval-effect.txt'
const deliveryFile = 'delivery.txt'
const bytes = 'Unit 24 original delivery bytes\n'
const approvalCall = 'u24-approval'
const presentCall = 'u24-present'
const approvalDone = 'U24_APPROVAL_DONE'
const deliveryDone = 'U24_DELIVERY_DONE'
const endpoint = (name: string) => (url: URL) => decodeURIComponent(url.pathname) === `/api/${name}`

function* tool(name: string, id: string, args: object): Iterable<StreamChunk> {
  const callId = brandString<ToolCallId>(id)
  const argumentsJson = JSON.stringify(args)
  yield { type: 'block-start', index: 0, blockType: 'tool-call' }
  yield { type: 'tool-call-delta', index: 0, id: callId, name, argumentsDelta: argumentsJson }
  yield { type: 'block-end', index: 0, block: { type: 'tool-call', id: callId, name, arguments: argumentsJson } }
  yield { type: 'usage', usage: { inputTokens: 10, outputTokens: 5 } }
  yield { type: 'finish', reason: { kind: 'tool-calls' } }
}

class FixtureModel extends LlmAdapter {
  constructor(private readonly workspace: string) { super() }

  override async listModels(route: string) { return [{ provider: route, id: model, name: model }] }
  override async resolveModel(route: string, name: string) {
    return { provider: route, id: name, name, contextWindow: 128_000 }
  }
  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const prompts = options.messages.filter(message => message.role === 'user')
      .flatMap(message => message.content)
      .flatMap(block => block.type === 'text' ? [block.text] : [])
    const prompt = prompts.findLast(value => value === 'U24_APPROVAL' || value === 'U24_DELIVERY')
    if (prompt === undefined) throw new Error('Missing Unit 24 fixture prompt')
    const isApproval = prompt === 'U24_APPROVAL'
    const callId = isApproval ? approvalCall : presentCall
    if (!options.messages.some(message => message.role === 'tool' && message.toolCallId === callId)) {
      if (isApproval) {
        yield* tool('bash', approvalCall, {
          command: `printf 'executed\\n' >> ${markerFile}`,
          workdir: this.workspace,
          description: 'Append a test-only marker',
          sandbox_permissions: 'danger-full-access',
          justification: reason,
        })
      } else {
        yield* tool('present', presentCall, { files: [{ path: deliveryFile, description: 'Unit 24 delivery' }] })
      }
      return
    }
    const text = isApproval ? approvalDone : deliveryDone
    yield { type: 'block-start', index: 0, blockType: 'text' }
    yield { type: 'text-delta', index: 0, text }
    yield { type: 'block-end', index: 0, block: { type: 'text', text } }
    yield { type: 'usage', usage: { inputTokens: 10, outputTokens: 5 } }
    yield { type: 'finish', reason: { kind: 'stop' } }
  }
}

function installViewer(host: WebScaffold) {
  const token = randomUUID()
  const peer = host.ctx.connection.createPeer({ principal: shareViewerPrincipal(shareId, actor) })
  let sharedSession: SessionId | undefined
  host.ctx.connection.authentication.register({
    authenticate(request) {
      const cookie = request.headers instanceof Headers ? request.headers.get('cookie') : request.headers.cookie
      return typeof cookie === 'string' && cookie.split(';').some(value => value.trim() === `${fixtureCookie}=${token}`)
        ? peer : undefined
    },
  })
  host.ctx.remoteAccess.registerPolicy('share-viewer', createViewerAccessPolicy({
    share: id => id === shareId && sharedSession !== undefined ? {
      shareId, sessionIds: [sharedSession], sessionMode: 'view', allowsFork: false, viewerAdmitted: true, stopped: false,
    } : undefined,
    viewerAdmitted: (id, candidate) => id === shareId && candidate.providerId === actor.providerId
      && candidate.tenantId === actor.tenantId && candidate.subjectId === actor.subjectId,
    sourceConfined: () => false,
    forks: { find: () => undefined, listForShare: () => [], allowsPrompt: () => ({
      ok: false, code: 'fork-ceiling-uninstalled', message: 'No fork in this fixture',
    }) },
    workspaces: () => host.ctx.workspaceRegistry.list(),
    offeredPlugins: () => [],
  }))
  return { token, share(session: SessionId) { sharedSession = session } }
}

type WireResult = { result?: { ok: boolean; value?: unknown; error?: { code?: string } } }

function postBody(method: string, args: object) {
  return JSON.stringify({ type: 'client-request', rpcId: randomUUID(), method, payload: { args } })
}

function browserFetch(page: Page, path: string, method: string, body?: string) {
  return page.evaluate(async ({ path, method, body }) => {
    const response = await fetch(path, {
      method,
      ...(body === undefined ? {} : { body, headers: { 'content-type': 'application/json' } }),
    })
    const text = await response.text()
    return { status: response.status, url: response.url, text }
  }, { path, method, body })
}

async function openViewer(browser: Browser, host: WebScaffold, token: string) {
  const page = await newEnglishPage(browser)
  await page.context().addCookies([{ name: fixtureCookie, value: token, url: host.baseUrl, httpOnly: true }])
  await page.goto(host.baseUrl, { waitUntil: 'domcontentloaded' })
  return page
}

async function viewerCanReadTimeline(viewer: Page, sessionId: SessionId, visibleText: string) {
  const args = { request: { address: { kind: 'session', sessionId }, maxMessages: 20 } }
  const response = await browserFetch(viewer, '/api/session/events', 'POST', postBody('session/events', args))
  expect(response.status).toBe(200)
  const result = (JSON.parse(response.text) as WireResult).result
  expect(result, response.text).toMatchObject({ ok: true })
  return result?.ok === true && JSON.stringify(result.value).includes(visibleText)
}

async function observeViewerEvents(page: Page) {
  const streamId = randomUUID()
  const frames: { type: string; event?: string; args?: unknown[] }[] = []
  page.on('websocket', socket => {
    if (!socket.url().endsWith('/api/remote.mux')) return
    socket.on('framereceived', ({ payload }) => {
      if (typeof payload !== 'string') return
      const frame = JSON.parse(payload)
      if (frame.streamId === streamId && frame.type === 'item') frames.push(frame.value)
    })
  })
  await page.evaluate(id => {
    const url = new URL('/api/remote.mux', location.href)
    url.protocol = url.protocol === 'https:' ? 'wss:' : 'ws:'
    const socket = new WebSocket(url)
    socket.addEventListener('open', () => {
      socket.send(JSON.stringify({ type: 'open', streamId: id, endpoint: '$events', payload: { args: {} } }))
    }, { once: true })
  }, streamId)
  await expect.poll(() => frames.some(frame => frame.type === 'ready'), { timeout: wait }).toBe(true)
  return frames
}

async function submit(page: Page, prompt: string) {
  const receipt = page.waitForResponse('**/api/session/prompt', { timeout: wait })
  const input = page.locator('[data-composer-input]').first()
  await input.fill(prompt)
  await input.press('Enter')
  const reply = await receipt
  expect(await reply.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
  const request = reply.request().postDataJSON() as { payload: { args: { request: { sessionId: SessionId } } } }
  return request.payload.args.request.sessionId
}

async function runScenario(run: (world: {
  host: WebScaffold; owner: Page; viewer: Page; identity: ReturnType<typeof installViewer>; workspace: string
}) => Promise<void>) {
  const temp = await mkdtemp(join(tmpdir(), 'dsh-unit24-'))
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  try {
    const overlay = join(temp, 'identity.overlay.yml')
    await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`)
    host = await launchWebScaffold({ extraOverlayPath: overlay })
    const workspace = join(host.workspaceCwd, 'workspace')
    const ctx = host.ctx
    ctx.effect(() => ctx.llm.registerAdapter([provider], new FixtureModel(workspace)), 'unit24 model')
    const identity = installViewer(host)
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    const executablePath = process.env.DSH_UNIT24_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
    browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
    const owner = await newEnglishPage(browser)
    await owner.goto(host.authenticatedUrl)
    await connectFreshWorkspace(owner, host.workspaceCwd)
    const viewer = await openViewer(browser, host, identity.token)
    expect(viewer.context()).not.toBe(owner.context())
    await run({ host, owner, viewer, identity, workspace })
  } finally {
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(temp, { recursive: true, force: true }) }
    }
  }
}

function approvalDecisions(events: readonly SessionEvent[]) {
  const asks = events.filter((event): event is SessionEvent<'approval/asked'> =>
    event.type === 'approval/asked' && event.data.callId === approvalCall)
  expect(asks).toHaveLength(1)
  return events.flatMap(event => event.type === 'approval/decided' && event.data.id === asks[0]?.data.id
    ? [event.data.outcome] : [])
}

async function markerEffects(workspace: string) {
  try {
    const content = await readFile(join(workspace, markerFile), 'utf8')
    expect(content).toMatch(/^(?:executed\n)+$/u)
    return content.trimEnd().split('\n').length
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return 0
    throw error
  }
}

function predict(flag: string, input: unknown) {
  return JSON.parse(execFileSync(process.env.DSH_UNIT24_JUDGE!, [flag], {
    encoding: 'utf8', input: JSON.stringify({id: 1, input}) + '\n',
  })).output
}

function verify(input: 'approval' | 'download', output: object) {
  const bin = process.env.DSH_UNIT24_JUDGE
  if (!bin) throw new Error('Run this suite through evidence/isolation/unit24-web-identity/run.sh')
  const result = execFileSync(bin, {
    input: JSON.stringify({ id: 1, input, output }) + '\n',
    encoding: 'utf8', timeout: 5000,
  })
  expect(JSON.parse(result), `${result.trim()}\n${JSON.stringify(output)}`).toMatchObject({ id: 1, verdict: 'accept' })
}

it('a viewer cannot settle the owner approval in a readable session', { timeout: 90_000 }, async () => {
  const stages = predict('--web-stages', [false, false, true])
  await runScenario(async ({ host, owner, viewer, identity, workspace }) => {
    const events: SessionEvent[] = []
    const off = host.ctx.on('session/event', (_session, event) => { events.push(event) })
    const settled = host.whenTurnSettled(60_000)
    void settled.catch(() => {})
    try {
      const sessionId = await submit(owner, 'U24_APPROVAL')
      const button = owner.locator('[data-approval-key]:visible', { hasText: reason })
        .getByRole('button', { name: 'Allow once', exact: true })
      await button.waitFor({ timeout: wait })
      identity.share(sessionId)
      const viewerSessionReadable = await viewerCanReadTimeline(viewer, sessionId, 'U24_APPROVAL')
      expect({decisions: approvalDecisions(events), effects: await markerEffects(workspace)}).toEqual(stages[0])
      const viewerEvents = await observeViewerEvents(viewer)

      const delivery = Promise.withResolvers<Route>()
      const resultPath = endpoint('$events/result')
      await owner.route(resultPath, route => { delivery.resolve(route) }, { times: 1 })
      const receipt = owner.waitForResponse(response => resultPath(new URL(response.url())), { timeout: wait })
      void receipt.catch(() => {})
      await button.click({ timeout: wait })
      const route = await Promise.race([delivery.promise, receipt.then(() => { throw new Error('Owner reply was not held') })])
      const { viewerReply, decisionsBeforeOwner, effectsBeforeOwner } = await (async () => {
        try {
          const replyBody = route.request().postData()
          if (replyBody === null) throw new Error('No request body on the owner reply')
          const refused = await browserFetch(viewer, new URL(route.request().url()).pathname, 'POST', replyBody)
          expect(refused.status).toBe(200)
          const viewerReply = (JSON.parse(refused.text) as WireResult).result
          expect(viewerReply).toMatchObject({ ok: false, error: { code: 'gateway/invocation-unavailable' } })
          const effectsBeforeOwner = await markerEffects(workspace)
          const decisionsBeforeOwner = approvalDecisions(events)
          expect({decisions: decisionsBeforeOwner, effects: effectsBeforeOwner}).toEqual(stages[1])
          return { viewerReply, decisionsBeforeOwner, effectsBeforeOwner }
        } finally {
          await route.continue()
        }
      })()
      const ownerReply = ((await (await receipt).json()) as WireResult).result
      expect(await settled).toBe(sessionId)
      await owner.getByText(approvalDone, { exact: true }).waitFor({ timeout: wait })
      await expect.poll(() => viewerEvents.some(frame => frame.event === 'api-session/status' &&
        frame.args?.[0] === sessionId && frame.args[1] === false), { timeout: wait }).toBe(true)
      const disk = await readPersistedEvents(host, sessionId)
      expect({decisions: approvalDecisions(disk), effects: await markerEffects(workspace)}).toEqual(stages[2])
      verify('approval', {
        viewerSessionReadable, viewerHasApprovalAction: viewerEvents.some(frame => frame.event === 'approval/request'),
        viewerReplyAccepted: viewerReply?.ok === true,
        decisionsBeforeOwner, effectsBeforeOwner, ownerReplyAccepted: ownerReply?.ok === true,
        finalDecisions: approvalDecisions(disk), finalEffects: await markerEffects(workspace),
      })
    } finally {
      off()
    }
  })
})

it('a viewer gets no file bytes through the download or authenticated media routes', { timeout: 90_000 }, async () => {
  const predicted = predict('--web-files', bytes)
  await runScenario(async ({ host, owner, viewer, identity, workspace }) => {
    const path = join(workspace, deliveryFile)
    await writeFile(path, bytes)
    const settled = host.whenTurnSettled(60_000)
    void settled.catch(() => {})
    const sessionId = await submit(owner, 'U24_DELIVERY')
    expect(await settled).toBe(sessionId)
    identity.share(sessionId)
    const viewerSessionReadable = await viewerCanReadTimeline(viewer, sessionId, deliveryDone)
    expect(viewerSessionReadable).toBe(predicted.timeline)
    const disk = await readPersistedEvents(host, sessionId)
    const delivered = disk.filter(event => event.type === 'deliverables/presented')
    expect(delivered).toEqual([expect.objectContaining({
      data: expect.objectContaining({ callId: presentCall, files: [expect.objectContaining({ path })] }),
    })])

    const stat = owner.waitForRequest('**/api/workspaceFiles/stat', { timeout: wait })
    const card = owner.locator('[data-presented-file]').getByRole('button', {
      name: `Preview ${path} in sidebar`, exact: true,
    })
    await card.click({ button: 'right', timeout: wait })
    const readBytes = owner.waitForRequest('**/api/workspaceFiles/readBytes', { timeout: wait })
    const download = owner.waitForEvent('download', { timeout: wait })
    await owner.getByRole('menuitem', { name: 'Download', exact: true }).click({ timeout: wait })
    const [saved, statRequest, bytesRequest] = await Promise.all([download, stat, readBytes])
    expect(saved.suggestedFilename()).toBe(deliveryFile)
    const ownerDownloaded = await readFile(await saved.path(), 'utf8')
    const media = fileMediaUrl(host.baseUrl, path)
    if (media === undefined) throw new Error('The delivered file has no media URL')
    const ownerMedia = await browserFetch(owner, media, 'GET')
    expect(ownerDownloaded).toBe(predicted.download)
    expect(ownerMedia.text).toBe(predicted.media)
    expect(ownerMedia.status).toBe(200)

    const readText = postBody('workspaceFiles/read', {
      workspaceFileScopeId: sessionId, path, range: {},
    })
    const ownerText = await browserFetch(owner, '/api/workspaceFiles/read', 'POST', readText)
    expect(JSON.parse(ownerText.text)).toMatchObject({ result: { ok: true, value: { text: bytes.trimEnd() } } })
    expect(new URL(ownerMedia.url).searchParams.has('v')).toBe(true)

    const viewerResponses = await Promise.all([
      browserFetch(viewer, new URL(statRequest.url()).pathname, 'POST', statRequest.postData()!),
      browserFetch(viewer, '/api/workspaceFiles/read', 'POST', readText),
      browserFetch(viewer, new URL(bytesRequest.url()).pathname, 'POST', bytesRequest.postData()!),
    ])
    const viewerMedia = await Promise.all([media, ownerMedia.url].flatMap(url => [
      browserFetch(viewer, url, 'GET'), browserFetch(viewer, url, 'HEAD'),
    ]))
    const viewerFileResponses = viewerResponses.map(response => {
      expect(response.status).toBe(200)
      const result = (JSON.parse(response.text) as WireResult).result
      expect(result).toMatchObject({ ok: false, error: { code: 'remote-access/denied' } })
      return result?.ok === false ? 'denied' : 'contents'
    })
    viewerFileResponses.push(...viewerMedia.map(response => response.status === 403 ? 'denied' : 'contents'))
    expect(viewerFileResponses).toEqual(predicted.reader)
    verify('download', {
      viewerSessionReadable, ownerDownloaded, ownerMedia: ownerMedia.text, viewerFileResponses,
      viewerReceivedBytes: [...viewerResponses, ...viewerMedia].some(response => response.text.includes(bytes.trim())),
    })
  })
})


it('retains the original owner approval while the shared timeline is being read',async () => {
  const stages = JSON.parse(execFileSync(process.env.DSH_UNIT24_JUDGE!, ['--web-stages'], {
    encoding:'utf8', input:JSON.stringify({id:0,input:[false,false,true]})+'\n',
  })).output
  await runScenario(async ({host,owner,viewer,identity,workspace}) => {
    const events:SessionEvent[] = []
    const off = host.ctx.on('session/event',(_session,event) => { events.push(event) })
    const settled = host.whenTurnSettled(60_000)
    void settled.catch(() => {})
    const check = async () => expect({decisions:approvalDecisions(events),effects:await markerEffects(workspace)}).toEqual(stages.shift())
    try {
      const sessionId = await submit(owner,'U24_APPROVAL')
      const panel = owner.locator('[data-approval-key]:visible',{hasText:reason})
      await panel.waitFor({timeout:wait})
      const original = await panel.getAttribute('data-approval-key')
      await check()
      identity.share(sessionId)
      expect(await viewerCanReadTimeline(viewer,sessionId,'U24_APPROVAL')).toBe(true)
      expect((await observeViewerEvents(viewer)).some(event => event.event === 'approval/request')).toBe(false)
      expect(await panel.getAttribute('data-approval-key')).toBe(original)
      await check()
      await panel.getByRole('button',{name:'Allow once',exact:true}).click()
      expect(await settled).toBe(sessionId)
      expect(approvalDecisions(await readPersistedEvents(host,sessionId))).toEqual(approvalDecisions(events))
      await check()
    } finally {off()}
  })
},90_000)


it('keeps the file with its declaring session when the reader opens the shared timeline',async () => {
  const ops = ['share','inspectOwner']
  const expected = JSON.parse(execFileSync(process.env.DSH_UNIT24_JUDGE!, ['--routeSteps'], {
    encoding:'utf8',input:JSON.stringify({id:1,input:ops})+'\n',
  })).output
  await runScenario(async ({host,owner,viewer,identity,workspace}) => {
    const path = join(workspace,deliveryFile)
    await writeFile(path,'sample')
    const settled = host.whenTurnSettled(60_000)
    void settled.catch(() => {})
    const sessionId = await submit(owner,'U24_DELIVERY')
    expect(await settled).toBe(sessionId)
    identity.share(sessionId)
    expect(await viewerCanReadTimeline(viewer,sessionId,deliveryDone)).toBe(expected[0].timeline)
    const original = (await readPersistedEvents(host,sessionId)).filter(e => e.type === 'deliverables/presented')
    expect(original).toHaveLength(1)
    expect(original[0]!.data.files[0]!.path).toBe(path)
    const card = owner.locator('[data-presented-file]').getByRole('button',{
      name:`Preview ${path} in sidebar`,exact:true,
    })
    await card.click({button:'right',timeout:wait})
    const saved = owner.waitForEvent('download',{timeout:wait})
    await owner.getByRole('menuitem',{name:'Download',exact:true}).click()
    const download = await saved
    expect(await readFile(await download.path(),'utf8')).toBe(expected[1].fileBodies[0])
    const media = fileMediaUrl(host.baseUrl,path)
    if (!media) throw Error('No media URL for the delivered file')
    const get = await browserFetch(owner,media,'GET')
    const head = await browserFetch(owner,get.url,'HEAD')
    expect([get.status,head.status]).toEqual(expected[1].status)
    expect([get.text,head.text]).toEqual(expected[1].fileBodies)
    expect((await readPersistedEvents(host,sessionId)).filter(e => e.type === 'deliverables/presented')).toEqual(original)
  })
},90_000)
