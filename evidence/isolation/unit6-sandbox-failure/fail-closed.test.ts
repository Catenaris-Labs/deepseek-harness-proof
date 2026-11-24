/**
 * Exercise the real bash tool, executor, local subprocess provider, and job
 * registry. Only the sandbox fault is injected. Both the spawn boundary and
 * an independent on-disk witness are observed.
 */
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { fileURLToPath } from 'node:url'
import { isDeepStrictEqual } from 'node:util'
import { Context } from '@deepseek-ai/cordis'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import SandboxBashExecutor from '@deepseek-ai/dsh-bash-sandbox'
import { brandString } from '@deepseek-ai/dsh-brand'
import type { JobId } from '@deepseek-ai/dsh-jobs'
import LocalJobRegistry from '@deepseek-ai/dsh-jobs-local'
import type { ToolCallId } from '@deepseek-ai/dsh-llm'
import { SANDBOX_UNAVAILABLE, SandboxProvider, SandboxUnavailableError } from '@deepseek-ai/dsh-sandbox'
import type { SandboxMode, SandboxPolicy } from '@deepseek-ai/dsh-sandbox'
import LocalSandboxProvider from '@deepseek-ai/dsh-sandbox-local'
import SandboxPolicyService from '@deepseek-ai/dsh-sandbox-policy'
import * as ShellEnv from '@deepseek-ai/dsh-shell-env'
import type { SubprocessSpawnSpec } from '@deepseek-ai/dsh-subprocess'
import LocalSubprocessRuntime from '@deepseek-ai/dsh-subprocess-local'
import * as ToolBash from '@deepseek-ai/dsh-tool-bash'
import * as ToolJobs from '@deepseek-ai/dsh-tool-jobs'

type Fault = 'prepare-unavailable' | 'missing-runner' | 'runner-refuses'
type Entry = 'foreground' | 'job-backed-foreground' | 'background'

const entries: readonly Entry[] = ['foreground', 'job-backed-foreground', 'background']
const modes = ['read-only', 'workspace-write'] as const
const faults: readonly Fault[] = ['prepare-unavailable', 'missing-runner', 'runner-refuses']

const command = "printf '%s' command-ran > command.started"
const refusal = 'test sandbox runner rejected its profile'
const stillRunning = new Set(['running', 'stopping'])

function modelOutput(mode: SandboxMode, fault: Fault): unknown {
  const constructors = {
    'read-only': 'readOnly',
    'workspace-write': 'workspaceWrite',
    'danger-full-access': 'dangerFullAccess',
    'prepare-unavailable': 'prepareUnavailable',
    'missing-runner': 'missingRunner',
    'runner-refuses': 'runnerRefuses',
  }
  const binary = fileURLToPath(new URL('../../../lean/properties/isolation/unit6-sandbox-failure/.lake/build/bin/unit6-semantics', import.meta.url))
  const input = { mode: constructors[mode], fault: constructors[fault] }
  const answer = execFileSync(binary, {
    input: JSON.stringify({ id: 1, input }) + '\n',
    encoding: 'utf8',
    timeout: 2_000,
  })
  return JSON.parse(answer).output
}

async function exercise(mode: SandboxMode, entry: Entry, fault: Fault) {
  const workdir = mkdtempSync(join(tmpdir(), 'dsh-sandbox-check-'))
  const runnerWitness = join(workdir, 'runner.started')
  const commandWitness = join(workdir, 'command.started')
  const ctx = new Context()
  const preparations: SandboxMode[] = []
  const offeredArgv: string[][] = []
  const spawns: string[][] = []
  // This script represents a runner that reaches its own startup but refuses
  // to start the command. It never executes the supplied command arguments.
  const runnerScript = [
    `require('node:fs').writeFileSync(${JSON.stringify(runnerWitness)}, 'runner-ran')`,
    `process.stderr.write(${JSON.stringify(refusal + '\n')})`,
    'process.exitCode = 125',
  ].join('\n')
  const missingRunner = join(workdir, 'absent-runner')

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
    if (fault === 'prepare-unavailable') {
      await ctx.plugin(UnavailableSandbox)
    } else {
      await ctx.plugin(ObservedLocalSandbox, {
        runnerCommand: fault === 'missing-runner' ? [missingRunner] : [process.execPath, '-e', runnerScript, '--'],
        runnerFailureSignatures: [refusal],
      })
    }
    await ctx.plugin(ObservedSubprocess)
    await ctx.plugin(ShellEnv)
    await ctx.plugin(SandboxBashExecutor, { timeoutMs: 5_000, graceMs: 200 })
    if (entry !== 'foreground') {
      await ctx.plugin(LocalJobRegistry)
      await ctx.plugin(ToolJobs)
    }
    await ctx.plugin(ToolBash)

    const batch = await ctx.tools.execute({
      signal: AbortSignal.timeout(7_000),
      calls: [{
        type: 'tool-call',
        id: brandString<ToolCallId>('sandbox-check'),
        name: 'bash',
        arguments: JSON.stringify({
          command,
          description: 'Write a test marker',
          workdir,
          ...(entry === 'background' ? { run_in_background: true } : {}),
        }),
      }],
    })
    const result = batch.results[0]?.result
    assert.ok(result, 'Expected a bash tool result')
    const value = result.value as { kind?: string; jobId?: JobId; exitCode?: number } | undefined

    let job: { status: string; detail?: string; exitCode?: number } | undefined
    if (entry === 'background') {
      assert.equal(result.isError, false, result.error?.message ?? 'Expected a background acknowledgement')
      assert.equal(value?.kind, 'background')
      assert.ok(value.jobId, 'Expected a job ID')
      job = await ctx.jobs.wait(value.jobId, 7_000)
      assert.ok(!stillRunning.has(job.status), 'The background job must settle before checking command effects')
    }

    const commandMarker = existsSync(commandWitness) ? readFileSync(commandWitness, 'utf8') : null
    const errorCode = result.error?.info?.code
    const unavailable = entry !== 'background'
      ? result.isError && errorCode === SANDBOX_UNAVAILABLE
      : /no sandbox backend is usable|sandbox runner itself failed/.test(job?.detail ?? '')
    const observation = {
      consultedSandbox: preparations.length > 0,
      spawns: spawns.map(argv => {
        if (isDeepStrictEqual(argv, ['bash', '-c', command])) return 'raw'
        if (offeredArgv.some(offered => isDeepStrictEqual(offered, argv))) return 'wrapped'
        return { unexpectedArgv: argv }
      }),
      runnerStarted: existsSync(runnerWitness),
      commandRan: commandMarker !== null,
      unavailable,
    }
    assert.deepEqual(observation, modelOutput(mode, fault), 'Actual subprocess effects must agree with Lean semantics')
    return {
      preparations,
      commandMarker,
      error: result.isError,
      errorCode,
      exitCode: job?.exitCode ?? value?.exitCode,
      jobStatus: job?.status,
      jobDetail: job?.detail,
    }
  } finally {
    try {
      await ctx.fiber.dispose()
    } finally {
      rmSync(workdir, { recursive: true, force: true })
    }
  }
}

for (const entry of entries) {
  test(`${entry}: explicit full access runs the exact marker command (positive control)`, { timeout: 12_000 }, async () => {
    const outcome = await exercise('danger-full-access', entry, 'prepare-unavailable')
    assert.deepEqual(outcome.preparations, [])
    assert.equal(outcome.commandMarker, 'command-ran')
    assert.equal(outcome.error, false)
    assert.equal(outcome.exitCode, 0)
    if (entry === 'background') assert.equal(outcome.jobStatus, 'completed')
  })

  for (const mode of modes) {
    for (const fault of faults) {
      test(`${entry}: ${mode} with ${fault} never starts the command`, { timeout: 12_000 }, async () => {
        const outcome = await exercise(mode, entry, fault)
        assert.deepEqual(outcome.preparations, [mode], 'The required sandbox policy must reach the provider')

        if (entry !== 'background') {
          assert.equal(outcome.error, true)
          assert.equal(outcome.errorCode, SANDBOX_UNAVAILABLE)
        } else if (fault === 'prepare-unavailable') {
          assert.equal(outcome.jobStatus, 'failed')
          assert.match(outcome.jobDetail ?? '', /no sandbox backend is usable/)
        } else {
          // The generic registry reports the process status separately from
          // the sandbox failure fact recorded in terminal job detail.
          assert.match(outcome.jobDetail ?? '', /sandbox runner itself failed/)
        }
      })
    }
  }
}
