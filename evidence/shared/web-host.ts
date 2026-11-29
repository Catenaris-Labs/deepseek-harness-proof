import { spawn, type ChildProcess } from 'node:child_process'
import { randomUUID } from 'node:crypto'
import { readFile, readdir } from 'node:fs/promises'
import { join } from 'node:path'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { expect } from 'vitest'
import { REPO_ROOT } from '../support.ts'

const limit = 17_000
type Ipc = { type: string; boundary?: string; sessionId?: string; error?: string }

export class RealHost {
  readonly pid: number
  readonly messages: Ipc[] = []
  readonly ready: Promise<string>
  private readonly exited: Promise<{ code: number | null; signal: NodeJS.Signals | null }>
  private output = ''

  constructor(private readonly child: ChildProcess) {
    if (child.pid === undefined) throw new Error('The test Host did not start')
    this.pid = child.pid
    const readiness = Promise.withResolvers<string>()
    const receive = (chunk: Buffer) => {
      this.output += String(chunk)
      const match = /dsh web: (http:\/\/[^\s]+)/u.exec(this.output)?.[1]
      if (match !== undefined) readiness.resolve(match)
    }
    child.stdout?.on('data', receive)
    child.stderr?.on('data', receive)
    child.on('message', message => { this.messages.push(message as Ipc) })
    child.once('error', error => readiness.reject(error))
    this.exited = new Promise(resolve => {
      child.once('exit', (code, signal) => {
        readiness.reject(new Error(`The Host exited before readiness (${code}, ${signal})\n${this.log()}`))
        resolve({ code, signal })
      })
    })
    const timer = setTimeout(() => readiness.reject(new Error(`Timed out launching test Host\n${this.log()}`)), 30_000)
    this.ready = readiness.promise.finally(() => clearTimeout(timer))
  }

  log(): string { return this.output.replace(/([?&]token=)[^\s&]+/gu, '$1<redacted>') }

  async flush(sessionId: string) {
    const from = this.messages.length
    this.child.send({ type: 'flush', sessionId })
    await expect.poll(() => this.messages.slice(from).find(message => message.sessionId === sessionId
      && (message.type === 'flushed' || message.type === 'flush-error')), { timeout: limit }).toMatchObject({ type: 'flushed' })
  }

  releaseClaim() { this.child.send({ type: 'release-claim' }) }

  async crash() {
    if (!this.child.kill('SIGKILL')) throw new Error(`Did not signal the test child ${this.pid}`)
    await this.waitForCrash()
  }

  async waitForCrash() {
    expect(await this.exited).toEqual({ code: null, signal: 'SIGKILL' })
  }

  async close() {
    if (this.child.exitCode !== null || this.child.signalCode !== null) return
    const timer = setTimeout(() => this.child.kill('SIGKILL'), 6_000)
    try {
      this.child.kill('SIGTERM')
      await this.exited
    } finally {
      clearTimeout(timer)
    }
  }
}

export function launchWebHost(world: string, modelURL: string, overlay: string, env: NodeJS.ProcessEnv = {}, port = 0): RealHost {
  const child = spawn(process.execPath, [
    join(REPO_ROOT, 'apps/cli/lib/bin.js'), '--profile', 'web',
    '--patch', overlay, '--no-open', '--port', String(port),
  ], {
    cwd: world,
    env: { ...process.env, NODE_OPTIONS: '', DSH_HOME: join(world, 'home'), DSH_AGENTS_HOME: join(world, 'agents'),
      DSH_TELEMETRY_DISABLED: '1', DEEPSEEK_API_KEY: 'proof-fixture-local-only', DEEPSEEK_BASE_URL: modelURL,
      ...env },
    stdio: ['ignore', 'pipe', 'pipe', 'ipc'],
  })
  return new RealHost(child)
}

export async function authenticate(url: string) {
  const login = await fetch(url, { redirect: 'manual' })
  const cookie = login.headers.get('set-cookie')?.split(';', 1)[0]
  if (login.status !== 303 || cookie === undefined) throw new Error('The test Web Host did not issue an authentication cookie')
  return async <T>(endpoint: string, request: object): Promise<T> => {
    const response = await fetch(new URL(`/api/${endpoint}`, url), {
      method: 'POST', headers: { 'content-type': 'application/json', cookie },
      body: JSON.stringify({ type: 'client-request', rpcId: randomUUID(), method: endpoint, payload: { args: { request } } }),
      signal: AbortSignal.timeout(limit),
    })
    const result = await response.json() as { result: { ok: true; value: T } | { ok: false; error: { code: string; message: string } } }
    if (!result.result.ok) throw new Error(`${endpoint}: ${result.result.error.code} ${result.result.error.message}`)
    return result.result.value
  }
}

export async function physicalLog(root: string, id: string): Promise<SessionEvent[]> {
  const entries = await readdir(root, { recursive: true, withFileTypes: true })
  const candidates = []
  for (const entry of entries) {
    if (!entry.isFile() || !entry.name.endsWith('.jsonl')) continue
    const text = await readFile(join(entry.parentPath, entry.name), 'utf8')
    const [first, ...rows] = text.trimEnd().split('\n')
    if (first === undefined) continue
    const header = JSON.parse(first) as { type: string; id?: string }
    if (header.type === 'session' && header.id === id) candidates.push(rows)
  }
  if (candidates.length !== 1) throw new Error(`Expected one active physical log for session ${id}, found ${candidates.length}`)
  return candidates[0]!.map(row => JSON.parse(row) as SessionEvent)
}
