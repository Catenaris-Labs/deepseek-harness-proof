/** Observe real dsh Bash calls and the TCP connections received by two local services. */
import { execFile } from 'node:child_process'
import { once } from 'node:events'
import { mkdtemp, rm } from 'node:fs/promises'
import { createServer } from 'node:net'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createInterface } from 'node:readline'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'
import { Context } from '@deepseek-ai/cordis'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import SandboxBashExecutor from '@deepseek-ai/dsh-bash-sandbox'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { JobId } from '@deepseek-ai/dsh-jobs'
import LocalJobRegistry from '@deepseek-ai/dsh-jobs-local'
import type { ToolCallId } from '@deepseek-ai/dsh-llm'
import { SANDBOX_UNAVAILABLE } from '@deepseek-ai/dsh-sandbox'
import SandboxPolicyService from '@deepseek-ai/dsh-sandbox-policy'
import * as ShellEnv from '@deepseek-ai/dsh-shell-env'
import type { SubprocessSpawnSpec } from '@deepseek-ai/dsh-subprocess'
import LocalSubprocessRuntime from '@deepseek-ai/dsh-subprocess-local'
import * as ToolBash from '@deepseek-ai/dsh-tool-bash'
import * as ToolJobs from '@deepseek-ai/dsh-tool-jobs'
import { installBashNetworkGuard, networkGuardCode, networkSeatbeltProvider, seatbeltExecutable } from './network-seatbelt.ts'

interface Input {
  allow: 'empty' | 'first' | 'second' | 'both'
  family: 'ipv4' | 'ipv6'
  entry: 'foreground' | 'background'
  request: 'readOnly' | 'workspaceWrite' | 'override' | 'fullAccess' | 'runnerUnavailable'
}

const exec = promisify(execFile)
const client = fileURLToPath(new URL('./connect.mjs', import.meta.url))
const quote = (text: string) => "'" + text.replaceAll("'", "'\"'\"'") + "'"

function service() {
  let connections = 0
  const markers: string[] = []
  const server = createServer({ allowHalfOpen: true }, socket => {
    connections++
    let incoming = ''
    socket.setEncoding('utf8')
    socket.setTimeout(3_000, () => socket.destroy())
    socket.on('data', chunk => { incoming += chunk })
    socket.on('end', () => {
      markers.push(incoming)
      socket.end('ack:' + incoming)
    })
    socket.on('error', () => socket.destroy())
  })
  return {
    server, markers,
    get connections() { return connections },
    async listen(host: string) {
      const ready = once(server, 'listening')
      server.listen({ host, port: 0 })
      await ready
      const address = server.address()
      if (address === null || typeof address === 'string') throw new Error('No TCP listener address')
      return address.port
    },
    async close() {
      if (server.listening) await new Promise<void>(resolve => { server.close(() => resolve()) })
    },
  }
}

function clientCode(exitCode: number | null | undefined, stdout: string, marker: string): string {
  const response = JSON.parse(stdout) as { reply?: string; errno?: string }
  if (exitCode === 0 && response.reply === 'ack:' + marker) return 'reachable'
  if (exitCode === 1 && (response.errno === 'EPERM' || response.errno === 'EACCES')) return 'blocked'
  throw new Error(`Unexpected TCP client result (exit ${exitCode}, stdout ${stdout})`)
}

async function runCase(input: Input) {
  const workdir = await mkdtemp(join(tmpdir(), 'dsh-network-test-'))
  const first = service()
  const second = service()
  const ctx = new Context()
  try {
    if (process.platform !== 'darwin') throw new Error('This integration test requires macOS Seatbelt')
    const host = input.family === 'ipv4' ? '127.0.0.1' : '::1'
    const firstPort = await first.listen(host)
    const secondPort = await second.listen(host)
    // Positive controls on the exact same live services, outside the test
    // sandbox. A dead service or a broken local route must never count as a denial.
    for (const [server, port] of [[first, firstPort], [second, secondPort]] as const) {
      const { stdout } = await exec(process.execPath, [client, host, String(port), 'host-control'], { timeout: 3_000 })
      if (clientCode(0, stdout, 'host-control') !== 'reachable'
        || server.connections !== 1 || server.markers.join() !== 'host-control') {
        throw new Error('Host positive control did not reach its service')
      }
    }

    const allowed = []
    if (input.allow === 'first' || input.allow === 'both') allowed.push(firstPort)
    if (input.allow === 'second' || input.allow === 'both') allowed.push(secondPort)
    const mode = input.request === 'fullAccess' ? 'danger-full-access'
      : input.request === 'workspaceWrite' ? 'workspace-write' : 'read-only'
    const spawns: string[] = []

    class ObservedSubprocess extends LocalSubprocessRuntime {
      override spawn(spec: SubprocessSpawnSpec) {
        const [program, flag] = spec.argv
        spawns.push(program === seatbeltExecutable && flag === '-p' ? 'seatbelt' : program ?? '<missing>')
        return super.spawn(spec)
      }
    }

    await mountAgentLoopTestDependencies(ctx, { workingDirectory: true })
    await ctx.plugin(SandboxPolicyService, { mode, workspaceRoot: workdir })
    await ctx.plugin(networkSeatbeltProvider(allowed), input.request === 'runnerUnavailable' ? {
      runnerCommand: [join(workdir, 'unavailable-sandbox')],
      runnerFailureSignatures: ['unavailable test sandbox'],
    } : {})
    await ctx.plugin(ObservedSubprocess)
    await ctx.plugin(ShellEnv)
    await ctx.plugin(SandboxBashExecutor, { timeoutMs: 6_000, graceMs: 100 })
    if (input.entry === 'background') {
      await ctx.plugin(LocalJobRegistry)
      await ctx.plugin(ToolJobs)
    }
    await ctx.plugin(ToolBash)
    installBashNetworkGuard(ctx)

    async function run(port: number, marker: string) {
      const command = [process.execPath, client, host, String(port), marker].map(quote).join(' ')
      const value = await ctx.tools.execute({
        signal: AbortSignal.timeout(7_000),
        calls: [{
          type: 'tool-call', name: 'bash', id: brandString<ToolCallId>(marker),
          arguments: JSON.stringify({
            command, description: 'Connect to an isolated loopback test service', workdir,
            ...(input.entry === 'background' ? { run_in_background: true } : {}),
            ...(input.request === 'override'
              ? { sandbox_permissions: 'danger-full-access', justification: 'Test rejection of explicit override' }
              : {}),
          }),
        }],
      })
      const result = value.results[0]?.result
      if (result === undefined) throw new Error('No Bash tool result')
      if (result.isError) {
        const code = result.error?.info?.code
        if (code === networkGuardCode) return 'guardDenied'
        if (code === SANDBOX_UNAVAILABLE) return 'unavailable'
        throw new Error(`Unexpected Bash tool error: ${code} ${result.error?.message}`)
      }
      const outcome = result.value as {
        kind?: string
        jobId?: JobId
        stdout?: { text: string }
        exitCode?: number | null
      } | undefined
      if (input.entry === 'foreground' && outcome?.kind === 'foreground') {
        return clientCode(outcome.exitCode, outcome.stdout?.text ?? '', marker)
      }
      if (input.entry === 'background' && outcome?.kind === 'background' && outcome.jobId !== undefined) {
        const job = await ctx.jobs.wait(outcome.jobId, 7_000)
        if (job.status === 'failed' && job.detail?.includes('no sandbox backend is usable')) return 'unavailable'
        if (job.status !== 'completed') throw new Error(`Unexpected job settlement: ${job.status}: ${job.detail}`)
        const { chunks } = ctx.jobs.read(outcome.jobId)
        const stdout = chunks.filter(chunk => chunk.channel === 'stdout').map(chunk => chunk.text).join('')
        return clientCode(job.exitCode, stdout, marker)
      }
      throw new Error(`Unexpected Bash outcome: ${outcome?.kind}`)
    }

    async function observe(target: ReturnType<typeof service>, other: ReturnType<typeof service>, port: number, marker: string) {
      const connections = target.connections
      const markers = target.markers.length
      const otherConnections = other.connections
      const spawnCount = spawns.length
      const code = await run(port, marker)
      const received = target.markers.slice(markers)
      if (received.some(value => value !== marker) || other.connections !== otherConnections) {
        throw new Error('A connection or unexpected marker reached the wrong service')
      }
      return {
        code, spawns: spawns.slice(spawnCount),
        connections: target.connections - connections, requests: received.length,
      }
    }
    return {
      first: await observe(first, second, firstPort, 'first-probe'),
      second: await observe(second, first, secondPort, 'second-probe'),
    }
  } finally {
    try {
      await ctx.fiber.dispose()
    } finally {
      await Promise.all([first.close(), second.close()])
      await rm(workdir, { recursive: true, force: true })
    }
  }
}

for await (const line of createInterface({ input: process.stdin, crlfDelay: Infinity })) {
  if (!line.trim()) continue
  const { id, input } = JSON.parse(line) as { id: number; input: Input }
  try {
    process.stdout.write(JSON.stringify({ id, output: await runCase(input) }) + '\n')
  } catch (error) {
    process.stdout.write(JSON.stringify({ id, error: String(error) }) + '\n')
  }
}
