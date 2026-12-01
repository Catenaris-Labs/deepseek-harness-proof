import { execFileSync } from 'node:child_process'
import { pathToFileURL } from 'node:url'
import { existsSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser, type Page } from 'playwright'
import { expect, it } from 'vitest'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { JobId, JobOutcome } from '@deepseek-ai/dsh-jobs'
import { LlmAdapter, type GenerateOptions, type StreamChunk, type ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SessionEvent, SessionId } from '@deepseek-ai/dsh-session'
import { defineTool } from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-tool-executor-ptc/types'
import type { JobFollowFrame } from '@deepseek-ai/dsh-api-job-controller/types'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'
import { launchWebScaffold, readPersistedEvents, watchConsole, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage, showSessionPanel } from '../support.ts'

const provider = 'unit19-scripted'
const model = 'unit19-model'
const limit = 16_000
const done = 'UNIT19_VERIFICATION_COMPLETE'
const id = (label: string) => brandString<ToolCallId>(`unit19-${label}`)
type Mode = 'native' | 'ptc'
type Content = readonly { type: string; text?: string }[]
function text(content: Content): string {
  return content.flatMap(block => block.type === 'text' && block.text !== undefined ? [block.text] : []).join('\n')
}

type Call = { id: ToolCallId; name: string; args: object }
type Step = (options: GenerateOptions) => string | Call[] | Promise<string | Call[]>

class ScriptedAdapter extends LlmAdapter {
  private next = 0
  constructor(private readonly script: readonly Step[]) { super() }

  override async listModels(route: string) { return [{ provider: route, id: model, name: model }] }
  override async resolveModel(route: string, name: string) {
    return { provider: route, id: name, name, contextWindow: 128_000 }
  }

  override async *stream(options: GenerateOptions): AsyncIterable<StreamChunk> {
    const step = this.script[this.next++]
    if (!step) throw new Error('Unexpected additional model request')
    const answer = await step(options)
    if (typeof answer === 'string') {
      yield { type: 'block-start', index: 0, blockType: 'text' }
      yield { type: 'text-delta', index: 0, text: answer }
      yield { type: 'block-end', index: 0, block: { type: 'text', text: answer } }
    } else {
      for (const [index, call] of answer.entries()) {
        expect(options.tools?.some(schema => schema.name === call.name)).toBe(true)
        const args = JSON.stringify(call.args)
        yield { type: 'block-start', index, blockType: 'tool-call' }
        yield { type: 'tool-call-delta', index, id: call.id, name: call.name, argumentsDelta: args }
        yield { type: 'block-end', index, block: { type: 'tool-call', id: call.id, name: call.name, arguments: args } }
      }
    }
    yield { type: 'usage', usage: { inputTokens: 20, outputTokens: 10 } }
    yield { type: 'finish', reason: { kind: typeof answer === 'string' ? 'stop' : 'tool-calls' } }
  }
}

async function openFixture(mode: Mode, fixture: string, steps: readonly Step[], jobTools = false) {
  const overlay = join(fixture, 'overlay.yml')
  await writeFile(overlay, `- id: agent-default-model\n  config:\n    provider: ${provider}\n    model: ${model}\n`
    + (jobTools ? '- id: tool-jobs\n  config:\n    completionDelivery: quiet\n    inlineOutputBytes: 0\n' : ''))
  const host = await launchWebScaffold({
    agentPresets: { default: mode === 'ptc' ? 'ptc' : 'standard' }, extraOverlayPath: overlay,
  })
  host.ctx.effect(() => host.ctx.llm.registerAdapter([provider], new ScriptedAdapter(steps)), 'unit19 scripted model')
  return host
}

async function openBrowser() {
  const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
  const executablePath = process.env.DSH_TOOL_JOB_RESULTS_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined)
  const browser = await chromium.launch(executablePath === undefined ? {} : { executablePath })
  return browser
}

async function connect(page: Page, host: WebScaffold) {
  await page.goto(host.authenticatedUrl)
  await connectFreshWorkspace(page, host.workspaceCwd)
  await page.getByRole('button', { name: 'Access mode, current: Workspace Write' }).waitFor({ timeout: limit })
}

async function submit(page: Page, prompt: string): Promise<SessionId> {
  const receipt = page.waitForResponse('**/api/session/prompt', { timeout: limit })
  const composer = page.locator('[data-composer-input]').first()
  await composer.fill(prompt)
  await composer.press('Enter')
  const reply = await receipt
  expect(await reply.json()).toMatchObject({ result: { ok: true, value: { accepted: true } } })
  const request = reply.request().postDataJSON() as { payload: { args: { request: { sessionId: SessionId } } } }
  return request.payload.args.request.sessionId
}

function checkLean(scenario: string, output: unknown) {
  const binary = process.env.DSH_TOOL_JOB_RESULTS_LEAN
  if (!binary) throw new Error('Run this suite through evidence/recovery/unit19-tool-job-results/run.sh')
  const result = execFileSync(binary, {
    input: JSON.stringify({ id: 1, input: scenario, output }) + '\n', encoding: 'utf8', timeout: 3_000,
  })
  expect(JSON.parse(result), JSON.stringify(output)).toMatchObject({ verdict: 'accept' })
}

function ptc(label: string, code: string): Call {
  return { id: id(`root-${label}`), name: 'run_code', args: { description: `Verify ${label} result ownership`, code } }
}

const slots = ['a', 'b', 'c'] as const
type Slot = typeof slots[number]
const pathFor = (slot: Slot) => `unit19-file-${slot}.txt`
const slotFor = (path: unknown) => slots.find(slot => pathFor(slot) === path)

function readOutcome(idValue: Slot, content: string, failed: boolean) {
  const matched = content.match(/READ_[AC]/gu) ?? []
  const value = failed && content.includes(pathFor('b')) ? 'MISSING_B' : matched.join(',')
  return { id: idValue, payload: { value, failed } }
}

type ReadMode = 'native' | 'ptc'
// smh may ask for one mode; the parallel-read observation is compared by smh.
const readInputs = (requestedInputs() as { mode: ReadMode }[] | undefined) ?? [{ mode: 'native' }, { mode: 'ptc' }]

async function observeReads({ mode }: { mode: ReadMode }) {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-tool-results-'))
  const committedAfter: number[] = []
  const gates = { a: Promise.withResolvers<void>(), b: Promise.withResolvers<void>(), c: Promise.withResolvers<void>() }
  const starts: string[] = []
  const physicalCompletion: string[] = []
  const live: SessionEvent[] = []
  let received: ReturnType<typeof readOutcome>[] = []
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let failed = false
  let stage = 'starting the read batch'
  try {
    const code = `const rows = await Promise.allSettled([${slots.map(slot =>
      `tools.read({file_path: ${JSON.stringify(pathFor(slot))}})`).join(',')}]);
for (const [index, row] of rows.entries()) {
  const slot = ['a', 'b', 'c'][index];
  const value = row.status === 'fulfilled' ? row.value.lines[0].text
    : String(row.reason).includes('unit19-file-b.txt') ? 'MISSING_B' : 'UNEXPECTED_ERROR';
  inspect('UNIT19_READ_' + slot + ':' + row.status + ':' + value);
}`
    const scaffold = await openFixture(mode, fixture, [
      options => {
        if (mode === 'ptc') {
          expect(options.tools?.map(schema => schema.name)).toEqual(['run_code'])
          return [ptc('reads', code)]
        }
        return slots.map(slot => ({ id: id(`read-${slot}`), name: 'read', args: { file_path: pathFor(slot) } }))
      },
      options => {
        const results = options.messages.filter(message => message.role === 'tool')
        if (mode === 'native') {
          received = results.map(result => {
            const slot = slots.find(label => result.toolCallId === id(`read-${label}`))
            if (slot === undefined) throw new Error('The model received an unknown read call ID')
            return readOutcome(slot, text(result.content), result.isError === true)
          })
        } else {
          expect(results.map(result => [result.toolCallId, result.isError])).toEqual([[id('root-reads'), false]])
          const body = text(results[0]!.content)
          received = [...body.matchAll(/UNIT19_READ_([abc]):(fulfilled|rejected):([A-Z_]+)/gu)]
            .map(([, slot, status, value]) => ({ id: slot as Slot, payload: { value: value!, failed: status === 'rejected' } }))
        }
        return done
      },
    ])
    host = scaffold
    scaffold.ctx.on('session/event', (_session, event) => { live.push(event) })
    scaffold.ctx.on('tools/execute', async (exec, next) => {
      const slot = exec.name === 'read' && slotFor((exec.arguments as { file_path?: string }).file_path)
      if (!slot) return next()
      starts.push(slot)
      await gates[slot].promise
      const result = await next()
      physicalCompletion.push(slot)
      return result
    }, { prepend: true })
    browser = await openBrowser()
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    await connect(page, scaffold)
    const workspace = join(scaffold.workspaceCwd, 'workspace')
    await writeFile(join(workspace, pathFor('a')), 'READ_A\n')
    await writeFile(join(workspace, pathFor('c')), 'READ_C\n')
    const settled = scaffold.whenTurnSettled(65_000)
    void settled.catch(() => {})
    const session = await submit(page, 'Read the three fixture paths in one parallel operation.')
    stage = 'releasing real read bodies in reverse order'
    await expect.poll(() => starts, { timeout: limit }).toEqual(slots)
    expect(physicalCompletion).toEqual([])
    gates.c.resolve()
    await expect.poll(() => physicalCompletion, { timeout: limit }).toEqual(['c'])
    const committed = () => live.filter(e => e.type === (mode === 'ptc' ? 'tool/ptc-dispatch' : 'tool/result'))
    committedAfter.push(committed().length)
    gates.b.resolve()
    await expect.poll(() => physicalCompletion, { timeout: limit }).toEqual(['c', 'b'])
    const beforeHead = live.filter(event => event.type === (mode === 'ptc' ? 'tool/ptc-dispatch' : 'tool/result'))
      .map(event => event.seq.toString())
    committedAfter.push(committed().length)
    gates.a.resolve()
    expect(await settled).toBe(session)

    stage = 'checking caller values and committed result identity'
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })
    const persisted = await readPersistedEvents(scaffold, session)
    const relevant = (events: SessionEvent[] | readonly SessionEvent[]) => events.filter(event =>
      ['tool/call', 'tool/result', 'tool/ptc-dispatch-start', 'tool/ptc-dispatch'].includes(event.type))
    expect(relevant(persisted)).toEqual(relevant(live))
    let commits: ReturnType<typeof readOutcome>[]
    let ids: string[]
    let parents: boolean[] = []
    if (mode === 'native') {
      const calls = persisted.filter(event => event.type === 'tool/call')
      ids = calls.map(event => event.data.callId.replace(id('read-'), ''))
      expect(calls.map(event => JSON.parse(event.data.arguments).file_path)).toEqual(slots.map(pathFor))
      commits = persisted.filter(event => event.type === 'tool/result').map(event => {
        const call = calls.find(entry => entry.data.callId === event.data.message.toolCallId)
        if (!call) throw new Error('No matching durable call for result')
        const slot = slotFor(JSON.parse(call.data.arguments).file_path)
        if (!slot) throw new Error('Unknown path in native read')
        return readOutcome(slot, text(event.data.message.content), event.data.message.isError === true)
      })
    } else {
      const calls = persisted.filter(event => event.type === 'tool/ptc-dispatch-start')
      ids = calls.map(event => event.data.subCallId.replace(`${id('root-reads')}:ptc:`, ''))
      parents = calls.map(event => event.data.parentCallId === id('root-reads'))
      expect(calls.map(event => (event.data.arguments as { file_path: string }).file_path)).toEqual(slots.map(pathFor))
      const results = persisted.filter(event => event.type === 'tool/ptc-dispatch')
      expect(results.map(event => event.data.subCallId)).toEqual(calls.map(event => event.data.subCallId))
      expect(results.map(event => [event.data.parentCallId, event.data.arguments]))
        .toEqual(calls.map(event => [event.data.parentCallId, event.data.arguments]))
      commits = results.map(event => {
        const slot = slotFor((event.data.arguments as { file_path: string }).file_path)
        if (!slot) throw new Error('Unknown path in PTC read')
        return readOutcome(slot, text(event.data.content), event.data.isError)
      })
    }
    expect(consoleWatch.pageErrors).toEqual([])
    return { starts, physicalCompletion, committedAfter, beforeHead, commits, received, ids, parents }
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    for (const gate of Object.values(gates)) gate.resolve()
    try {
      await browser?.close()
    } finally {
      try {
        await host?.close().catch(error => { if (!failed) throw error })
      } finally {
        await rm(fixture, { recursive: true, force: true })
      }
    }
  }
}

it.each(readInputs)('$mode commits reverse-completing reads under the correct call IDs', input => {
  const binary = process.env.DSH_TOOL_JOB_RESULTS_LEAN
  if (!binary) throw new Error('Run this suite through evidence/recovery/unit19-tool-job-results/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeReads)
}, 100_000)

const jobLabels = ['A', 'B', 'C', 'F'] as const
type JobLabel = typeof jobLabels[number]
type JobRead = { jobId: string; status: string; markers: string[]; detail: string }
type ReadStage = 'running' | 'final' | 'repeat'
const failureTool = 'unit19_job_failure'
const fixtureLabel = 'UNIT19_FIXTURE_F'
const failureDetail = 'UNIT19_PRODUCER_FAILED'
const jobKey = (label: JobLabel) => label === 'F' ? fixtureLabel : `${label}_RUN`
const gatePath = (label: JobLabel) => `unit19-${label}.release`
const markerTokens = (value: string) => value.match(/\b[ABCF]_(?:RUN|END)\b/gu) ?? []

function recordFor<T>(items: Partial<Record<JobLabel, T>>, label: JobLabel): T {
  const value = items[label]
  if (value === undefined) throw new Error(`Missing ${label} fixture observation`)
  return value
}

function initialJob(label: JobLabel): Call {
  if (label === 'F') return { id: id('start-F'), name: failureTool, args: {} }
  const command = [
    `printf '%s\\n' ${label}_RUN`,
    `for i in $(seq 1 1600); do [ -f ${gatePath(label)} ] && break; sleep 0.05; done`,
    `printf '%s\\n' ${label}_END`,
    `exit ${label === 'B' ? 7 : 0}`,
  ].join('\n')
  return { id: id(`start-${label}`), name: 'bash', args: { command, description: `Start job ${label}`, run_in_background: true } }
}

function modelTool(options: GenerateOptions, callId: ToolCallId): string {
  const row = options.messages.filter(message => message.role === 'tool').find(message => message.toolCallId === callId)
  if (row === undefined || row.isError) throw new Error(`No successful model-facing result for ${callId}`)
  return text(row.content)
}

function parseJobId(value: string): JobId {
  const found = /\b(bash-[a-f0-9]{16})\b/u.exec(value)?.[1]
  if (found === undefined) throw new Error(`No job ID in launch result: ${value}`)
  return brandString<JobId>(found)
}

async function observeFollow(page: Page) {
  const opened = new Map<string, { sessionId: string; jobId: string; frames: JobFollowFrame[] }[]>()
  await page.routeWebSocket('**/api/remote.mux', client => {
    const server = client.connectToServer()
    const streams = new Map<string, { sessionId: string; jobId: string; frames: JobFollowFrame[] }>()
    client.onMessage(raw => {
      const message = JSON.parse(String(raw)) as { type: string; streamId: string; endpoint?: string;
        payload?: { args?: { request?: { sessionId: string; jobId: string } } } }
      if (message.type === 'open' && message.endpoint === 'job/follow') {
        const request = message.payload?.args?.request
        if (request === undefined) throw new Error('No request payload in job/follow')
        const observation = { ...request, frames: [] as JobFollowFrame[] }
        streams.set(message.streamId, observation)
        const registrations = opened.get(request.jobId) ?? []
        registrations.push(observation)
        opened.set(request.jobId, registrations)
      }
      server.send(raw)
    })
    server.onMessage(raw => {
      const message = JSON.parse(String(raw)) as { type: string; streamId: string; value: JobFollowFrame }
      if (message.type === 'item') streams.get(message.streamId)?.frames.push(message.value)
      client.send(raw)
    })
  })
  return opened
}

// An smh run of the parallel-read observation skips the job cases.
it.skipIf(process.env.SMH_FLAG === '--observe').each(['native', 'ptc'] as const)('%s joins job start, snapshots, and output by job ID', async (mode) => {
  const fixture = await mkdtemp(join(tmpdir(), 'dsh-job-ownership-'))
  const failure = Promise.withResolvers<JobOutcome>()
  const allowRunningRead = Promise.withResolvers<void>()
  const allowFinalRead = Promise.withResolvers<void>()
  const starts: Partial<Record<JobLabel, JobId>> = {}
  const reads: Record<ReadStage, Partial<Record<JobLabel, JobRead>>> = { running: {}, final: {}, repeat: {} }
  const live: SessionEvent[] = []
  let failProducer: (() => void) | undefined
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  let workspace: string | undefined
  let failed = false
  let stage = 'starting the four background jobs'
  try {
    function jobOutputCalls(phase: ReadStage): Call[] {
      const calls = jobLabels.map(label => ({
        id: id(`${phase}-${label}`), name: 'job_output', args: { job_id: recordFor(starts, label) },
      }))
      if (mode === 'native') return calls
      const code = calls.map((call, index) => {
        const label = jobLabels[index]
        return `{ const r = await tools.job_output(${JSON.stringify(call.args)});
  inspect('UNIT19_RESULT_${label}|' + r.job.id + '|' + r.job.status + '|' + (r.text.match(/\\b[ABCF]_(?:RUN|END)\\b/g) || []).join(',') + '|' + (r.job.detail ?? '') + '|UNIT19_END'); }`
      }).join('\n')
      return [ptc(phase, code)]
    }

    function capture(options: GenerateOptions, phase: ReadStage) {
      if (mode === 'native') {
        for (const label of jobLabels) {
          const result = modelTool(options, id(`${phase}-${label}`))
          const match = /\[status: ([a-z]+)(?:, ([^\n]*))?\]\s*$/u.exec(result)
          if (match === null || match[1] === undefined) throw new Error(`No job status for ${phase} ${label}: ${result}`)
          reads[phase][label] = { jobId: recordFor(starts, label), status: match[1],
            detail: match[2] ?? '', markers: markerTokens(result) }
        }
      } else {
        const result = modelTool(options, id(`root-${phase}`))
        for (const [, label, jobId, status, markers, detail] of result.matchAll(/UNIT19_RESULT_([ABCF])\|(bash-[a-f0-9]{16})\|([a-z]+)\|([A-Z_,]*)\|([^\n]*?)\|UNIT19_END/gu)) {
          reads[phase][label as JobLabel] = { jobId: jobId!, status: status!, detail: detail!, markers: markers ? markers.split(',') : [] }
        }
      }
      expect(Object.keys(reads[phase])).toEqual(jobLabels)
    }

    const scaffold = await openFixture(mode, fixture, [
      () => {
        const calls = jobLabels.map(initialJob)
        if (mode === 'native') return calls
        return [ptc('start', calls.map((call, index) => {
          const label = jobLabels[index]
          return `{ const job = await tools.${call.name}(${JSON.stringify(call.args)});
  inspect('UNIT19_JOB_${label}|' + ${label === 'F' ? 'job' : 'job.jobId'}); }`
        }).join('\n'))]
      },
      async options => {
        if (mode === 'native') {
          for (const label of jobLabels) starts[label] = parseJobId(modelTool(options, id(`start-${label}`)))
        } else {
          const result = modelTool(options, id('root-start'))
          for (const [, label, jobId] of result.matchAll(/UNIT19_JOB_([ABCF])\|(bash-[a-f0-9]{16})/gu)) {
            starts[label as JobLabel] = parseJobId(jobId!)
          }
        }
        expect(Object.keys(starts)).toEqual(jobLabels)
        await allowRunningRead.promise
        return jobOutputCalls('running')
      },
      async options => {
        capture(options, 'running')
        await allowFinalRead.promise
        return jobOutputCalls('final')
      },
      options => {
        capture(options, 'final')
        return jobOutputCalls('repeat')
      },
      options => {
        capture(options, 'repeat')
        return done
      },
    ], true)
    host = scaffold
    scaffold.ctx.on('session/event', (_session, event) => { live.push(event) })
    // The production Bash producer reports a subprocess that exits 7 as
    // completed (exit code 7). A controlled second producer exercises a
    // genuine registry-level failed settlement, with its own output ring.
    scaffold.ctx.tools.register(defineTool({
      name: failureTool,
      description: 'Start the isolated failure producer for this fixture.',
      parameters: {},
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: `started background job ${value}` }] },
      async execute(_args, exec) {
        if (exec.agent === undefined) throw new Error('The fixture job requires an owning session')
        return scaffold.ctx.jobs.start({
          kind: 'bash', owner: exec.agent.id, label: fixtureLabel,
          toolCall: { callId: exec.callId, rootCallId: exec.rootCallId },
          run(job) {
            job.append('F_RUN\n', { channel: 'stdout' })
            failProducer = () => {
              job.append('F_END\n', { channel: 'stderr' })
              failure.resolve({ status: 'failed', detail: failureDetail })
            }
            return { done: failure.promise, cancel: () => failure.resolve({ status: 'killed' }) }
          },
        })
      },
    }))
    browser = await openBrowser()
    const page = await newEnglishPage(browser)
    const consoleWatch = watchConsole(page)
    const observed = await observeFollow(page)
    await connect(page, scaffold)
    const cwd = join(scaffold.workspaceCwd, 'workspace')
    workspace = cwd
    const settled = scaffold.whenTurnSettled(80_000)
    void settled.catch(() => {})
    const session = await submit(page, 'Start and observe the four background fixtures.')
    const panel = (await showSessionPanel(page)).locator('[data-session-panel-section="background-jobs"]')
    const row = (label: JobLabel) => panel.getByRole('listitem').filter({
      has: page.locator('[data-job-label]', { hasText: jobKey(label) }),
    })
    const outputAt = (label: JobLabel) => row(label).locator('[data-terminal-output]')
    async function displayOutput(label: JobLabel) {
      const control = row(label).locator('button[aria-expanded]').first()
      await control.waitFor({ timeout: limit })
      if (await control.getAttribute('aria-expanded') !== 'true') await control.click()
      await outputAt(label).waitFor({ timeout: limit })
    }

    const stages = JSON.parse(execFileSync(process.env.DSH_TOOL_JOB_RESULTS_LEAN!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:jobLabels})+'\n',
    })).output
    const finalWeb = stages.at(-1)
    async function checkpoint() {
      const expected = stages.shift()
      const registry = scaffold.ctx.jobs
      await expect.poll(() => jobLabels.map(label => {
        const key = recordFor(starts,label)
        const entry = registry.get(key,session)
        const text = registry.readAt(key,0,session).chunks.map(chunk => chunk.text).join('')
        return [entry?.status,markerTokens(text)]
      }), {timeout:limit}).toEqual(expected)
    }
    stage = 'confirming running status and non-consuming Web reads'
    await expect.poll(() => Object.keys(starts).length, { timeout: limit }).toBe(jobLabels.length)
    expect(live.filter(event => event.type === 'job/settled')).toEqual([])
    for (const label of jobLabels) {
      await expect.poll(() => row(label).locator('[data-state]').getAttribute('data-state'), { timeout: limit }).toBe('ongoing')
      await displayOutput(label)
      await expect.poll(async () => markerTokens(await outputAt(label).innerText()), { timeout: limit }).toEqual([`${label}_RUN`])
      const jobId = recordFor(starts, label)
      await expect.poll(() => observed.get(jobId)?.at(-1)?.frames[0], { timeout: limit })
        .toMatchObject({ type: 'opened', job: { id: jobId, status: 'running' } })
      expect(observed.get(jobId)?.at(-1)?.sessionId).toBe(session)
    }
    await checkpoint()
    allowRunningRead.resolve()
    await expect.poll(() => Object.keys(reads.running).length, { timeout: limit }).toBe(jobLabels.length)

    stage = 'settling background jobs out of order and cancelling one from Web'
    async function settledJob(label: JobLabel, status: string) {
      await expect.poll(() => live.find(event => event.type === 'job/settled' && event.data.jobId === starts[label])?.data,
        { timeout: limit }).toMatchObject({ status })
    }
    await writeFile(join(cwd, gatePath('B')), '')
    await settledJob('B', 'completed')
    await checkpoint()
    if (failProducer === undefined) throw new Error('The failure producer never started')
    failProducer()
    await settledJob('F', 'failed')
    await checkpoint()
    await writeFile(join(cwd, gatePath('A')), '')
    await settledJob('A', 'completed')
    await checkpoint()
    const kill = row('C').locator('[data-kill-state]')
    await kill.click()
    await expect.poll(() => kill.getAttribute('data-kill-state')).toBe('armed')
    const killed = page.waitForResponse('**/api/job/kill', { timeout: limit })
    await kill.click()
    const killReply = await killed
    expect(killReply.request().postDataJSON()).toMatchObject({ payload: { args: { request: {
      sessionId: session, jobId: starts.C,
    } } } })
    expect(await killReply.json()).toMatchObject({ result: { ok: true, value: { outcome: 'requested' } } })
    await settledJob('C', 'killed')
    await checkpoint()

    stage = 'matching terminal Web output to the original job IDs'
    const browserValues: Partial<Record<JobLabel, JobRead>> = {}
    const dots = { A: 'done', B: 'warning', C: 'warning', F: 'error' }
    const status = { A: 'completed', B: 'completed', C: 'killed', F: 'failed' }
    for (const label of jobLabels) {
      await expect.poll(() => row(label).locator('[data-state]').getAttribute('data-state'), { timeout: limit }).toBe(dots[label])
      await displayOutput(label)
      const idValue = recordFor(starts, label)
      await expect.poll(() => observed.get(idValue)?.at(-1)?.frames.find(frame => frame.type === 'status'),
        { timeout: limit }).toMatchObject({ type: 'status', job: { id: idValue, status: status[label] } })
      const terminal = observed.get(idValue)?.at(-1)?.frames.find(frame => frame.type === 'status')
      if (terminal === undefined) throw new Error(`No terminal frame for ${label}`)
      const expected = label === 'C' ? ['C_RUN'] : [`${label}_RUN`, `${label}_END`]
      await expect.poll(async () => markerTokens(await outputAt(label).innerText()), { timeout: limit }).toEqual(expected)
      browserValues[label] = { jobId: terminal.job.id, status: terminal.job.status,
        markers: markerTokens(await outputAt(label).innerText()), detail: terminal.job.detail ?? '' }
      if (terminal.job.detail !== undefined) {
        await expect.poll(() => row(label).textContent(), { timeout: limit }).toContain(terminal.job.detail)
      }
    }
    expect(jobLabels.map(label => {
      const report = recordFor(browserValues,label)
      return [report.status,report.markers]
    })).toEqual(finalWeb)
    allowFinalRead.resolve()
    expect(await settled).toBe(session)
    await page.getByText(done, { exact: true }).waitFor({ timeout: limit })

    stage = 'checking durable job identity, read cursors, and receiving-model results'
    const persisted = await readPersistedEvents(scaffold, session)
    const registered = persisted.filter(event => event.type === 'job/registered')
    const finished = persisted.filter(event => event.type === 'job/settled')
    expect([...registered, ...finished].map(event => event.data.owner)).toEqual(jobLabels.concat(jobLabels).map(() => session))
    expect(registered.map(event => event.data.jobId)).toEqual(jobLabels.map(label => starts[label]))
    expect(finished.map(event => event.data.jobId)).toEqual(['B', 'F', 'A', 'C'].map(label => starts[label as JobLabel]))
    const committed = persisted.filter(event => event.type === 'tool/result')
    const nativeRequests = persisted.filter(event => event.type === 'tool/call')
    const subRequests = persisted.filter(event => event.type === 'tool/ptc-dispatch-start')
    function requestId(label: JobLabel, phase: ReadStage): string {
      if (mode === 'native') {
        const call = nativeRequests.find(event => event.data.callId === id(`${phase}-${label}`))
        if (call === undefined) throw new Error(`No durable native ${phase} read`)
        return JSON.parse(call.data.arguments).job_id
      }
      const call = subRequests.filter(event => event.data.parentCallId === id(`root-${phase}`))[jobLabels.indexOf(label)]
      if (call?.data.name !== 'job_output') throw new Error(`No durable PTC ${phase} read`)
      return (call.data.arguments as { job_id: string }).job_id
    }
    const jobs = jobLabels.map((label, index) => {
      const start = registered[index]!
      const end = finished.find(event => event.data.jobId === start.data.jobId)
      const owner = start.data.toolCall
      if (owner === undefined || end === undefined) throw new Error(`Missing owner or terminal record for ${label}`)
      expect(end.data.toolCall).toEqual(owner)
      if (mode === 'native') {
        expect(owner.callId).toBe(id(`start-${label}`))
        expect(owner.rootCallId).toBe(owner.callId)
        expect(committed.find(event => event.data.message.toolCallId === owner.callId)?.data.message.isError).toBe(false)
      } else {
        const call = subRequests.find(event => event.data.subCallId === owner.callId)
        expect(call?.data.parentCallId).toBe(id('root-start'))
        expect(call?.data.rootCallId).toBe(owner.rootCallId)
        expect(call?.data.subCallId).toBe(`${id('root-start')}:ptc:${index + 1}`)
      }
      const early = recordFor(reads.running, label)
      const final = recordFor(reads.final, label)
      const repeat = recordFor(reads.repeat, label)
      const browserResult = recordFor(browserValues, label)
      expect([requestId(label, 'running'), requestId(label, 'final'), requestId(label, 'repeat'), repeat.jobId])
        .toEqual([early.jobId, final.jobId, final.jobId, final.jobId])
      return {
        label, startedId: starts[label], registeredId: start.data.jobId, runningId: early.jobId,
        finalId: final.jobId, observedId: browserResult.jobId, runningStatus: early.status,
        terminalStatus: end.data.status, terminalDetail: end.data.detail,
        modelDetail: final.detail, observedDetail: browserResult.detail,
        modelStatus: final.status, observedStatus: browserResult.status, runningOutput: early.markers,
        finalOutput: final.markers, repeatOutput: repeat.markers, browserOutput: browserResult.markers,
        nestedOwner: owner.callId !== owner.rootCallId,
      }
    })
    expect(consoleWatch.pageErrors).toEqual([])
    checkLean(mode === 'native' ? 'nativeJobs' : 'ptcJobs', { parallel: null, jobs })
  } catch (error) {
    failed = true
    throw new Error(`Failed while ${stage}: ${String(error)}`, { cause: error })
  } finally {
    failure.resolve({ status: 'killed' })
    allowRunningRead.resolve()
    allowFinalRead.resolve()
    const cwd = workspace
    if (cwd !== undefined) {
      await Promise.allSettled(['A', 'B', 'C'].map(label => writeFile(join(cwd, gatePath(label as JobLabel)), '')))
    }
    try {
      await browser?.close()
    } finally {
      try {
        await host?.close().catch(error => { if (!failed) throw error })
      } finally {
        await rm(fixture, { recursive: true, force: true })
      }
    }
  }
}, 120_000)
