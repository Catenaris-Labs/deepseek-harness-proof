/**
 * Run the real bash tool, executor, local subprocess provider and job registry
 * for one sandbox mode, fault and entry. Only the sandbox fault is injected.
 * The answer reports the spawn boundary, an independent on-disk witness and
 * the tool or job result as observed. Spawns are canonicalized: the raw
 * command argv is `raw`, an argv the provider offered is `wrapped`.
 */
import { serveProbe } from '../../shared/probe-stream.mjs'
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { isDeepStrictEqual } from 'node:util'
import { Context } from '@deepseek-ai/cordis'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import SandboxBashExecutor from '@deepseek-ai/dsh-bash-sandbox'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { JobId } from '@deepseek-ai/dsh-jobs'
import LocalJobRegistry from '@deepseek-ai/dsh-jobs-local'
import type { ToolCallId } from '@deepseek-ai/dsh-llm'
import { SandboxProvider, SandboxUnavailableError } from '@deepseek-ai/dsh-sandbox'
import type { SandboxMode, SandboxPolicy } from '@deepseek-ai/dsh-sandbox'
import LocalSandboxProvider from '@deepseek-ai/dsh-sandbox-local'
import SandboxPolicyService from '@deepseek-ai/dsh-sandbox-policy'
import * as ShellEnv from '@deepseek-ai/dsh-shell-env'
import type { SubprocessSpawnSpec } from '@deepseek-ai/dsh-subprocess'
import LocalSubprocessRuntime from '@deepseek-ai/dsh-subprocess-local'
import * as ToolBash from '@deepseek-ai/dsh-tool-bash'
import * as ToolJobs from '@deepseek-ai/dsh-tool-jobs'

interface Input {
  mode: 'readOnly' | 'workspaceWrite' | 'dangerFullAccess'
  fault: 'prepareUnavailable' | 'missingRunner' | 'runnerRefuses'
  entry: 'foreground' | 'jobBackedForeground' | 'background'
}

const modes: Record<Input['mode'], SandboxMode> = {
  readOnly: 'read-only', workspaceWrite: 'workspace-write', dangerFullAccess: 'danger-full-access',
}
const command = "printf '%s' command-ran > command.started"
const refusal = 'test sandbox runner rejected its profile'

async function runCase(input: Input) {
  const mode = modes[input.mode]
  const workdir = mkdtempSync(join(tmpdir(), 'dsh-sandbox-check-'))
  const runnerWitness = join(workdir, 'runner.started')
  const commandWitness = join(workdir, 'command.started')
  const ctx = new Context()
  const preparations: SandboxMode[] = []
  const offeredArgv: string[][] = []
  const spawns: string[][] = []
  // A runner that reaches its own startup but refuses to start the command.
  const runnerScript = [
    `require('node:fs').writeFileSync(${JSON.stringify(runnerWitness)}, 'runner-ran')`,
    `process.stderr.write(${JSON.stringify(refusal + '\n')})`,
    'process.exitCode = 125',
  ].join('\n')

  class UnavailableSandbox extends SandboxProvider {
    override async confine(_argv: readonly string[], policy: SandboxPolicy): Promise<never> {
      preparations.push(policy.mode)
      throw new SandboxUnavailableError(policy.mode)
    }
  }

  class ObservedLocalSandbox extends LocalSandboxProvider {
    override async confine(...args: Parameters<LocalSandboxProvider['confine']>) {
      preparations.push(args[1].mode)
      const wrapped = await super.confine(...args)
      offeredArgv.push([...wrapped.argv])
      return wrapped
    }
  }

  class ObservedSubprocess extends LocalSubprocessRuntime {
    override spawn(spec: SubprocessSpawnSpec) {
      spawns.push([...spec.argv])
      return super.spawn(spec)
    }
  }

  try {
    await mountAgentLoopTestDependencies(ctx, { workingDirectory: true })
    await ctx.plugin(SandboxPolicyService, { mode, workspaceRoot: workdir })
    if (input.fault === 'prepareUnavailable') {
      await ctx.plugin(UnavailableSandbox)
    } else {
      await ctx.plugin(ObservedLocalSandbox, {
        runnerCommand: input.fault === 'missingRunner'
          ? [join(workdir, 'absent-runner')]
          : [process.execPath, '-e', runnerScript, '--'],
        runnerFailureSignatures: [refusal],
      })
    }
    await ctx.plugin(ObservedSubprocess)
    await ctx.plugin(ShellEnv)
    await ctx.plugin(SandboxBashExecutor, { timeoutMs: 5_000, graceMs: 200 })
    if (input.entry !== 'foreground') {
      await ctx.plugin(LocalJobRegistry)
      await ctx.plugin(ToolJobs)
    }
    await ctx.plugin(ToolBash)

    const batch = await ctx.tools.execute({
      signal: AbortSignal.timeout(7_000),
      calls: [{
        type: 'tool-call', id: brandString<ToolCallId>('sandbox-check'), name: 'bash',
        arguments: JSON.stringify({
          command, description: 'Write a test marker', workdir,
          ...(input.entry === 'background' ? { run_in_background: true } : {}),
        }),
      }],
    })
    const result = batch.results[0]?.result
    if (result === undefined) throw new Error('Expected a bash tool result')
    const value = result.value as { kind?: string; jobId?: JobId } | undefined
    let job: { status: string; detail?: string } | undefined
    if (!result.isError && value?.kind === 'background' && value.jobId !== undefined) {
      job = await ctx.jobs.wait(value.jobId, 7_000)
    }
    const detail = job?.detail ?? ''
    return {
      consultedSandbox: preparations.length > 0,
      spawns: spawns.map(argv => {
        if (isDeepStrictEqual(argv, ['bash', '-c', command])) return 'raw'
        if (offeredArgv.some(offered => isDeepStrictEqual(offered, argv))) return 'wrapped'
        return 'unexpected'
      }),
      runnerStarted: existsSync(runnerWitness),
      commandRan: existsSync(commandWitness) && readFileSync(commandWitness, 'utf8') === 'command-ran',
      unavailable: input.entry === 'background'
        ? /no sandbox backend is usable|sandbox runner itself failed/.test(detail)
        : result.isError && result.error?.info?.code === 'SANDBOX_UNAVAILABLE',
      isError: result.isError,
      code: result.error?.info?.code ?? null,
      kind: value?.kind ?? null,
      jobStatus: job?.status ?? null,
      jobDetail: job === undefined ? null : detail,
      preparedModes: preparations,
    }
  } finally {
    try {
      await ctx.fiber.dispose()
    } finally {
      rmSync(workdir, { recursive: true, force: true })
    }
  }
}

void serveProbe(runCase)
