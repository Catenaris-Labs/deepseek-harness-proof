import { execFileSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, type Browser } from 'playwright'
import { it, expect } from 'vitest'
import { MockAdapter, toolCallResponse, textResponse } from '../../../../packages/core/agent-loop/tests/mock-adapter.ts'
import { launchWebScaffold, readPersistedEvents, type WebScaffold } from '../scaffold.ts'
import { connectFreshWorkspace, newEnglishPage } from '../support.ts'

it.each(['deny-root', 'deny-child', 'allow-child'])('binds each workspace-write approval (%s)', async mode => {
  const plan = JSON.parse(execFileSync(process.env.DSH_U52_LEAN!, ['--predict'], {
    input: JSON.stringify({id: 1, input: [mode !== 'deny-root',mode === 'allow-child']}) + '\n', encoding: 'utf8',
  })).output
  const world = await mkdtemp(join(tmpdir(), 'u52-consent-'))
  let host: WebScaffold | undefined
  let browser: Browser | undefined
  try {
    const overlay = join(world, 'overlay.yml')
    await writeFile(overlay, '- id: agent-default-model\n  config:\n    provider: unit52\n    model: scripted\n')
    host = await launchWebScaffold({agentPresets: {default: 'ptc'}, extraOverlayPath: overlay})
    const marker = join(host.workspaceCwd, 'workspace', 'consent.txt')
    const inner = { file_path: marker, content: 'unit52 consent', sandbox_permissions: 'workspace-write',
      justification: 'Create consent.txt inside the disposable test workspace.' }
    const root = {description: 'Run the file consent fixture', code: 'inspect(await tools.write(' + JSON.stringify(inner) + '))',
      sandbox_permissions: 'workspace-write', justification: 'Run this program once in the disposable workspace.' }
    const adapter = new MockAdapter([toolCallResponse('u52-root', 'run_code', root), textResponse('U52 finished')])
    const frames = JSON.parse(execFileSync(process.env.DSH_U52_LEAN!, ['--journal-steps'], {
      input: JSON.stringify({id: 1, input: [mode !== 'deny-root', mode === 'allow-child']}) + '\n', encoding: 'utf8',
    })).output
    const pending = new Map<string, string>()
    const decided: [string | undefined, string][] = []
    const observed: object[] = []
    function capture() {
      observed.push({pending: [...pending.values()], decided: [...decided], written: existsSync(marker)})
    }
    const ctx = host.ctx
    ctx.on('session/event', (_session, event) => {
      if (event.type === 'approval/asked') pending.set(event.data.id, event.data.callId)
      else if (event.type === 'approval/decided') {
        decided.push([pending.get(event.data.id), event.data.outcome])
        pending.delete(event.data.id)
      } else return
      capture()
    })
    ctx.effect(() => ctx.llm.registerAdapter(['unit52'], adapter), 'unit52 fixture model')
    const chrome = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'
    browser = await chromium.launch(existsSync(chrome) ? {executablePath: chrome} : {})
    const page = await newEnglishPage(browser)
    await page.goto(host.authenticatedUrl)
    await connectFreshWorkspace(page, host.workspaceCwd)
    await page.locator('[aria-label^="Access mode"]').click()
    await page.getByRole('menuitem', {name: 'Read Only'}).click()
    await page.locator('[aria-label="Access mode, current: Read Only"]').waitFor()
    const settled = host.whenTurnSettled(45000)
    void settled.catch(() => {})
    const input = page.locator('[data-composer-input]').first()
    await input.fill('Run the controlled consent fixture.')
    await input.press('Enter')
    const stages = JSON.parse(execFileSync(process.env.DSH_U52_LEAN!, ['--web-stages'], {
      encoding:'utf8', input:JSON.stringify({id:1,input:[mode !== 'deny-root',mode === 'allow-child']})+'\n',
    })).output
    async function checkControls() {
      const panels = page.locator('[data-approval-key]:visible')
      const shows = async (reason:string) => (await panels.filter({hasText:reason}).count()) > 0
      expect(await Promise.all([shows(root.justification),shows(inner.justification)])).toEqual(stages.shift())
    }
    const presentBeforeAnswer: boolean[] = []
    async function answer(reason: string, allow: boolean) {
      const panel = page.locator('[data-approval-key]:visible').filter({hasText: reason})
      const button = panel.getByRole('button', {name: allow ? 'Allow once' : /^(Deny|Reject)$/u, exact: true})
      await button.waitFor({timeout: 12000})
      await checkControls()
      expect(existsSync(marker)).toBe(plan.before[presentBeforeAnswer.length])
      presentBeforeAnswer.push(existsSync(marker))
      await button.click()
    }
    await answer(root.justification, mode !== 'deny-root')
    if (mode !== 'deny-root') await answer(inner.justification, mode === 'allow-child')
    const sessionId = await settled
    await page.getByText('U52 finished', {exact: true}).waitFor()
    await checkControls()
    await page.reload()
    await page.getByText('U52 finished', {exact:true}).waitFor()
    await checkControls()
    const events = await readPersistedEvents(host, sessionId)
    const asks = events.flatMap(e => e.type === 'approval/asked' ? [e.data] : [])
    const decisions = events.flatMap(e => e.type === 'approval/decided' ? [e.data] : [])
    expect(decisions.map(d => d.id)).toEqual(asks.map(a => a.id))
    expect(new Set(asks.map(a => a.id)).size).toBe(asks.length)
    const child = events.flatMap(e => e.type === 'tool/ptc-dispatch-start' ? [e.data] : [])
    expect(child.map(c => [c.name, c.subCallId, c.parentCallId, c.rootCallId])).toEqual(
      mode === 'deny-root' ? [] : [['write', 'u52-root:ptc:1', 'u52-root', 'u52-root']])
    capture()
    expect(observed).toEqual(frames)
    const content = existsSync(marker) ? await readFile(marker, 'utf8') : null
    const trace = {asked: asks.map(a => a.callId), decisions: decisions.map(d => d.outcome), presentBeforeAnswer, content}
    function judge(output: object, reason?: string) {
      const reply = execFileSync(process.env.DSH_U52_LEAN!, {encoding: 'utf8', input: JSON.stringify({id: 1, input: mode, output}) + '\n'})
      expect(JSON.parse(reply), JSON.stringify(output)).toMatchObject(reason ? {verdict: 'reject', reason} : {verdict: 'accept'})
    }
    expect({before:presentBeforeAnswer, asks:trace.asked, content}).toEqual(plan)
    judge(trace)
    judge({...trace, asked: ['wrong']}, 'approval binding')
    judge({...trace, presentBeforeAnswer: [true]}, 'before decision')
    judge({...trace, content: content === null ? 'unit52 consent' : null}, 'file effect')
  } finally {
    try { await browser?.close() } finally {
      try { await host?.close() } finally { await rm(world, {recursive: true, force: true}) }
    }
  }
}, 75000)
