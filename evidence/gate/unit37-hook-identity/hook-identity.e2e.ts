import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { chromium, type Browser } from 'playwright'
import { expect, it } from 'vitest'
import { defineTool, type ToolExecution } from '@deepseek-ai/dsh-tools'
import type {} from '@deepseek-ai/dsh-user-approval'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const fields = ['callId', 'agent', 'toolSet'] as const
const challengeFields = [...fields, 'parent', 'schema', 'rootCallId', 'token'] as const
const name = 'unit37_marker'
const reason = 'Review the Unit 37 marker'
const done = 'UNIT37_SETTLED'

function responseScript(id: string) {
  const block = { type: 'tool-call', id, name, arguments: '{}' }
  return [
    { kind: 'chunks', chunks: [
      { type: 'block-start', index: 0, blockType: 'tool-call' },
      { type: 'tool-call-delta', index: 0, id, name, argumentsDelta: '{}' },
      { type: 'block-end', index: 0, block },
      { type: 'finish', reason: { kind: 'tool-calls' } },
    ] },
    { kind: 'chunks', chunks: [
      { type: 'block-start', index: 0, blockType: 'text' },
      { type: 'text-delta', index: 0, text: done },
      { type: 'block-end', index: 0, block: { type: 'text', text: done } },
      { type: 'finish', reason: { kind: 'stop' } },
    ] },
  ]
}

function check(mode: string, output: object, reason?: string) {
  const binary = process.env.DSH_UNIT37_JUDGE!
  const result = execFileSync(binary, { input: JSON.stringify({ id: 1, input: mode, output }) + '\n', encoding: 'utf8' })
  expect(JSON.parse(result)).toMatchObject(reason ? { verdict: 'reject', reason } : { verdict: 'accept' })
}

const fixed = process.env.DSH_UNIT37_ORIGINAL !== '1'
// An smh run records the identity observation of the five base cases on either version;
// the fixed version's frozen-field checks and write challenges run only outside it.
const observing = process.env.SMH_MODE !== undefined || process.env.SMH_FLAG === '--observe'
type Case = { choice: 'allow' | 'deny'; protect: boolean; cached: boolean; challenge?: typeof challengeFields[number] }
const baseCases: Case[] = [
  { choice: 'allow', protect: false, cached: false }, { choice: 'deny', protect: false, cached: false },
  { choice: 'allow', protect: true, cached: false }, { choice: 'deny', protect: true, cached: false },
  { choice: 'allow', protect: false, cached: true },
]
const inputs = (requestedInputs() as Case[] | undefined) ?? baseCases
const challengeCases: Case[] = challengeFields.map(challenge => ({ choice: 'allow', protect: false, cached: false, challenge }))

async function observeApproval({ choice, protect, cached, challenge }: Case) {
  const temp = await mkdtemp(join(tmpdir(), 'dsh-unit37-'))
  const id = `u37-${choice}-${protect ? 'locked' : 'stock'}`
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  const refs = new Map<object, number>()
  function ref(value?: object) {
    if (value === undefined) return 0
    if (!refs.has(value)) refs.set(value, refs.size + 1)
    return refs.get(value)!
  }
  function observe(stage: string, exec: ToolExecution) {
    return { stage, identity: { callId: exec.callId, agent: ref(exec.agent), toolSet: ref(exec.toolSet), session: exec.agent?.session.id },
      locked: fields.map(field => {
        const desc = Object.getOwnPropertyDescriptor(exec, field)
        if (!desc || !('value' in desc)) throw new Error('Expected own data field ' + field)
        if (!observing) expect(desc.writable).toBe(!fixed && !protect && stage !== 'result')
        return !desc.writable && !desc.configurable
      }) }
  }
  const visits: ReturnType<typeof observe>[] = []
  const approvals: { agent: number; session: string; callId?: string }[] = []
  let terminalWritesRejected: boolean[] = []
  function challengeLockedFields(exec: ToolExecution) {
    // Distinct inert values, restricted to fields already verified non-writable and non-configurable.
    if (!fields.every(field => {
      const d = Object.getOwnPropertyDescriptor(exec, field)
      return d && 'value' in d && d.writable === false && d.configurable === false
    })) throw new Error('Write challenge requires locked fields')
    return fields.map(field => !Reflect.set(exec, field, Symbol('unit37 inert value')))
  }
  const attempts: { stage: string; rejected: boolean[] }[] = []
  try {
    const replayOverride = join(temp, 'override.json')
    await writeFile(replayOverride, JSON.stringify(responseScript(id)))
    const scaffold = await launchWebScaffold({ replayFixture: join(temp, 'override-only.jsonl'), replayOverride, compareReplaySession: false })
    host = scaffold
    const ctx = scaffold.ctx
    ctx.tools.register(defineTool({
      name, description: 'Return one local verification marker.', parameters: {},
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
      async execute(_args, exec) { visits.push(observe('body', exec)); return 'U37_BODY' },
    }))
    ctx.on('tools/pre-execute', async (exec, next) => {
      if (exec.name !== name) return next()
      if (protect) {
        for (const field of fields) Object.defineProperty(exec, field, { writable: false, configurable: false })
        attempts.push({ stage: 'policy', rejected: challengeLockedFields(exec) })
      }
      visits.push(observe('policy', exec))
      return { kind: 'ask', reason }
    }, { prepend: true })
    ctx.on('approval/request', async (req, next) => {
      if (req.toolName === name) {
        expect('toolSet' in req).toBe(false)
        approvals.push({ agent: ref(req.agent), session: req.agent.session.id, callId: req.callId })
      }
      return next()
    }, { prepend: true })
    ctx.tools.guard(exec => { if (exec.name === name) visits.push(observe('guard', exec)) })
    ctx.on('tools/execute', async (exec, next) => {
      if (exec.name !== name) return next()
      if (challenge) {
        expect(Object.isSealed(exec)).toBe(true)
        const before = exec[challenge]
        expect(Reflect.set(exec, challenge, Symbol('unit37 replacement'))).toBe(false)
        expect(exec[challenge]).toBe(before)
      }
      if (protect) attempts.push({ stage: 'wrapper', rejected: challengeLockedFields(exec) })
      visits.push(observe('wrapper', exec))
      if (cached) return { isError: false, value: 'U37_BODY', content: [{ type: 'text', text: 'U37_BODY' }] }
      const original = exec.signal
      exec.signal = AbortSignal.any([original])
      try { return await next() } finally { exec.signal = original }
    })
    ctx.on('tools/post-execute', async (exec, _result, next) => {
      if (exec.name === name) visits.push(observe('post', exec))
      return next()
    })
    ctx.on('tools/result', exec => {
      if (exec.name !== name) return
      visits.push(observe('result', exec))
      // Only probe a finalized, frozen object. No alternate principal or capability enters dispatch.
      if (Object.isFrozen(exec)) terminalWritesRejected = challengeLockedFields(exec)
    })
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch({ executablePath: process.env.DSH_UNIT37_CHROMIUM ?? (existsSync(chrome) ? chrome : undefined) })
    const page = await newEnglishPage(browser)
    await page.goto(scaffold.authenticatedUrl)
    await connectFreshWorkspace(page, scaffold.workspaceCwd)
    const settled = scaffold.whenTurnSettled(45000)
    void settled.catch(() => {})
    const composer = page.locator('[data-composer-input]').first()
    await composer.fill('Request approval for the local marker.')
    await composer.press('Enter')
    const panel = page.locator('[data-approval-key]:visible').filter({ hasText: reason })
    const answer = panel.getByRole('button', { name: choice === 'allow' ? 'Allow once' : /^(Deny|Reject)$/u, exact: true })
    await answer.waitFor({ timeout: 18000 })
    expect(visits.map(v => v.stage)).toEqual(['policy'])
    expect(approvals).toHaveLength(1)
    await answer.click()
    const session = await settled
    const events = await readPersistedEvents(scaffold, session)
    const declarations = events.flatMap(e => e.type === 'assistant/message' ? e.data.message.content.filter(b => b.type === 'tool-call') : [])
    const starts = events.filter(e => e.type === 'tool/call')
    const asks = events.filter(e => e.type === 'approval/asked')
    const decisions = events.filter(e => e.type === 'approval/decided')
    const results = events.filter(e => e.type === 'tool/result')
    for (const rows of [declarations, starts, asks, decisions, results]) expect(rows).toHaveLength(1)
    const [start] = starts, [ask] = asks, [decision] = decisions, [result] = results
    // Check the parsed records independently of the Lean projection. The test
    // tool carries only a text marker, with no user-defined identity metadata.
    const durableFields = new Set<string>()
    for (const row of [declarations[0], start, ask, decision, result]) {
      JSON.stringify(row, (key, value) => { durableFields.add(key); return value })
    }
    expect(durableFields.has('callId')).toBe(true)
    expect(durableFields.has('agent')).toBe(false)
    expect(durableFields.has('toolSet')).toBe(false)
    expect([declarations[0].name, start.data.name, ask.data.toolName]).toEqual([name,name,name])
    expect(declarations[0].id).toBe(id)
    expect(decision.data.outcome).toBe(choice === 'allow' ? 'allowed-once' : 'rejected')
    if (choice === 'allow') {
      expect(result.data.message.content).toEqual([{ type: 'text', text: 'U37_BODY' }])
      expect(!!result.data.message.isError).toBe(false)
    } else {
      expect(JSON.stringify(result.data.message.content)).not.toContain('U37_BODY')
    }
    expect(approvals[0].agent).toBe(ref(ctx.agents.get(session)))
    const challengeStages = !protect ? [] : choice === 'allow' ? ['policy','wrapper'] : ['policy']
    expect(attempts).toEqual(challengeStages.map(stage => ({ stage, rejected: [true,true,true] })))
    const trace = { session, declared: declarations[0].id, started: start.data.callId, asked: ask.data.callId,
      requestId: ask.data.id, decisionId: decision.data.id, outcome: decision.data.outcome, resultId: result.data.message.toolCallId,
      startSeq: start.seq, askSeq: ask.seq, decisionSeq: decision.seq, endSeq: result.seq, sources: result.sourceEventSeqs,
      failed: !!result.data.message.isError, approvalAgent: approvals[0].agent, approvalCall: approvals[0].callId,
      approvalSession: approvals[0].session, visits, terminalWritesRejected }
    console.info(choice, JSON.stringify({ protect, attempts, stages: visits.map(v => [v.stage, v.locked]), terminalWritesRejected, outcome: trace.outcome }))
    const first = visits[0]!.identity
    const observation = {
      stages: visits.map(v => v.stage),
      sameIdentity: visits.every(v => v.identity.callId === id && v.identity.session === session
        && v.identity.agent === first.agent && v.identity.toolSet === first.toolSet),
      agentPresent: first.agent > 0 && first.toolSet > 0,
      approvalMatches: approvals[0].agent === first.agent && approvals[0].session === session && approvals[0].callId === id,
      durableCalls: [trace.declared, trace.started, trace.asked, trace.resultId].map(value => value === id),
      requestMatches: trace.requestId !== '' && trace.requestId === trace.decisionId,
      sourcedAtStart: JSON.stringify(trace.sources) === JSON.stringify([trace.startSeq]),
      ordered: trace.startSeq < trace.askSeq && trace.askSeq < trace.decisionSeq && trace.decisionSeq < trace.endSeq,
      outcome: trace.outcome, failed: trace.failed,
      bodyResult: JSON.stringify(result.data.message.content).includes('U37_BODY'),
      challenges: attempts.filter(attempt => attempt.rejected.every(Boolean)).map(attempt => attempt.stage),
    }
    if (observing) return observation
    if (cached) {
      expect(visits.map(v => v.stage)).toEqual(['policy', 'guard', 'wrapper', 'post', 'result'])
      expect(trace.requestId).toBe(trace.decisionId)
      expect(trace.sources).toEqual([trace.startSeq])
      expect([trace.started, trace.asked, trace.resultId]).toEqual([id, id, id])
      for (const field of fields) check('direct/' + field, trace, 'no unique body')
      check('binding', trace, 'dispatch count or stage order')
      return observation
    }
    check('binding', trace)
    if (choice === 'allow') {
      check('direct/callId', trace)
      check('direct/agent', trace, 'insufficient direct evidence')
      check('direct/toolSet', trace, 'insufficient direct evidence')
      check('direct/callId', { ...trace, declared: 'different-declaration' }, 'direct evidence differs')
    }
    check('immutable', trace, fixed || protect ? undefined : 'runtime fields not all locked')
    check('binding', { ...trace, decisionId: 'another-approval' }, 'journal binding')
    check('binding', { ...trace, sources: [result.seq] }, 'journal binding')
    if (choice === 'allow') {
      for (const field of fields) {
        const copy = structuredClone(trace)
        const body = copy.visits.find(v => v.stage === 'body')!
        if (field === 'callId') body.identity.callId = 'different-call' as typeof body.identity.callId
        else body.identity[field]++
        check('binding', copy, 'runtime identity')
        check('direct/' + field, copy, field === 'toolSet' ? 'insufficient direct evidence' : 'direct evidence differs')
      }
    }
    return observation
  } finally {
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(temp, { recursive: true, force: true }) }
    }
  }
}

it.each(inputs)('$choice traces a native approval (test-only identity lock: $protect, cached: $cached)', input => {
  const binary = process.env.DSH_UNIT37_JUDGE
  if (!binary) throw new Error('Run this suite through evidence/gate/unit37-hook-identity/run.sh')
  return compareInputs(pathToFileURL(binary), '--observe', [input], observeApproval)
}, 75000)

it.skipIf(observing || !fixed).each(challengeCases)('allow refuses replacing $challenge on the fixed version', async input => {
  await observeApproval(input)
}, 75000)
