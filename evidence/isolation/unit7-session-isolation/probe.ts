/**
 * Replay grant changes via the real sandbox policy service. Every observation
 * calls the ordinary write tool and reads the target from disk independently.
 * A second path calls the filesystem provider with deliberately retained
 * policy objects to check the per-call snapshot boundary.
 */
import { mkdir, mkdtemp, readFile, realpath, rm, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { createInterface } from 'node:readline'
import { fileURLToPath } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import type { Agent } from '@deepseek-ai/dsh-agent'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import { mountAgentLoopTestDependencies } from '@deepseek-ai/dsh-agent-loop-testkit'
import { brandString } from '@deepseek-ai/dsh-brand'
import { SandboxedFileSystem } from '@deepseek-ai/dsh-fs-sandbox'
import type { ToolCallId } from '@deepseek-ai/dsh-llm'
import type { SandboxExecutionPolicy } from '@deepseek-ai/dsh-sandbox'
import SandboxPolicyService from '@deepseek-ai/dsh-sandbox-policy'
import { SESSION_FORMAT_VERSION, Session, type SessionId } from '@deepseek-ai/dsh-session'
import * as ToolFs from '@deepseek-ai/dsh-tool-fs'
import WorkingDirectory from '@deepseek-ai/dsh-working-directory'
import { assertWorkspaceOutsideTemp } from '../../../upstream/scripts/snapshot-workspace-parent.ts'

type Owner = 'a' | 'b'
type Handle = 'primary' | 'duplicate' | 'peer'
type Plan = 'single' | 'duplicate' | 'overlap'
type Change = { owner: Owner; handle: Handle; active: boolean }
type Input = {
  owner: Owner
  plan: Plan
  revocation: 'explicit' | 'unload'
  seeded: boolean
}

const roots = ['workspaceA', 'workspaceB', 'fallback', 'shared', 'extra'] as const

function changes({ owner, plan }: Input): Change[] {
  const revokePrimary = { owner, handle: 'primary', active: false } as const
  switch (plan) {
    case 'single': return [revokePrimary]
    case 'duplicate': return [
      { owner, handle: 'duplicate', active: true },
      revokePrimary,
      { owner, handle: 'duplicate', active: false },
    ]
    case 'overlap': {
      const peer = owner === 'a' ? 'b' : 'a'
      return [
        { owner: peer, handle: 'peer', active: true },
        revokePrimary,
        { owner: peer, handle: 'peer', active: false },
      ]
    }
  }
}

function session(owner: Owner, cwd: string): Session {
  const id = brandString<SessionId>(owner)
  return Session.create(id, undefined, {
    id, cwd, version: SESSION_FORMAT_VERSION, createdAt: 0, isSeeded: false,
  })
}

function agentFor(live: Session, scope: Context): Agent {
  return { id: live.id, session: live, ctx: scope } as Agent
}

async function diskContents(path: string): Promise<string> {
  try {
    return await readFile(path, 'utf8')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return 'missing'
    throw error
  }
}

async function runCase(input: Input) {
  const fixtureParent = process.env.DSH_UNIT7_FIXTURE_PARENT ?? fileURLToPath(new URL('.', import.meta.url))
  const fixture = await mkdtemp(join(fixtureParent, '.fixtures-'))
  const ctx = new Context()
  try {
    const base = await realpath(fixture)
    assertWorkspaceOutsideTemp(base)
    const paths = new Map(roots.map(root => [root, join(base, root)]))
    for (const path of paths.values()) await mkdir(path)
    const pathOf = (root: typeof roots[number]) => {
      const path = paths.get(root)
      if (path === undefined) throw new Error(`Unknown root ${root}`)
      return path
    }
    const labels = new Map([...paths].map(([root, path]) => [path, root]))
    const labelOf = (path: string) => labels.get(path) ?? path
    const sessions = {
      a: session('a', pathOf('workspaceA')),
      b: session('b', pathOf('workspaceB')),
    }
    const owner = sessions[input.owner]

    await mountAgentLoopTestDependencies(ctx)
    await ctx.plugin(SandboxPolicyService, {
      mode: 'workspace-write', workspaceRoot: pathOf('fallback'),
      additionalWritableRoots: [pathOf('shared')],
    })
    await ctx.plugin(SandboxedFileSystem, { cwd: pathOf('fallback') })
    await ctx.plugin(WorkingDirectory, { defaultDirectory: pathOf('fallback') })
    await ctx.plugin(AgentLoop, { agents: [] })
    await ctx.plugin(ToolFs, { read: false, readImage: false, edit: false })
    const a = agentFor(sessions.a, (await ctx.plugin(() => {})).ctx)
    const b = agentFor(sessions.b, (await ctx.plugin(() => {})).ctx)
    const restoredScope = (await ctx.plugin(() => {})).ctx

    function resolve(live: Session | undefined) {
      return ctx.sandboxPolicy.resolve(live === undefined ? {} : { session: live })
    }
    function policyShape(policy: SandboxExecutionPolicy) {
      return {
        sessionId: policy.sessionId ?? 'agentless',
        workspace: labelOf(policy.workspaceRoot),
        extra: (policy.additionalWritableRoots ?? []).map(labelOf),
        mode: policy.mode,
      }
    }

    let callNumber = 0
    async function observe(
      policy: SandboxExecutionPolicy,
      perform: (file: string, marker: string) => Promise<string>,
    ) {
      const writes = []
      for (const root of roots) {
        const file = join(pathOf(root), `write-${++callNumber}.txt`)
        if (input.seeded) await writeFile(file, 'original')
        const code = await perform(file, 'written')
        writes.push({ root, code, contents: await diskContents(file) })
      }
      return { policy: policyShape(policy), writes }
    }

    async function observeLive(agent: Agent | undefined) {
      return observe(resolve(agent?.session), async (file, marker) => {
        const batch = await ctx.tools.execute({
          signal: AbortSignal.timeout(5_000),
          ...agent === undefined ? {} : { agent },
          calls: [{
            type: 'tool-call', name: 'write', id: brandString<ToolCallId>(`write-${callNumber}`),
            arguments: JSON.stringify({ file_path: file, content: marker }),
          }],
        })
        const result = batch.results[0]?.result
        if (result === undefined) throw new Error('Missing result from the real write tool')
        return result.isError ? result.error?.info?.code ?? result.error?.message ?? 'unclassified-error' : 'ok'
      })
    }

    function observeRetained(policy: SandboxExecutionPolicy) {
      return observe(policy, async (file, marker) => {
        try {
          await ctx.fs.writeText(await ctx.fs.resolve(file), marker, undefined, undefined, policy)
          return 'ok'
        } catch (error) {
          return (error as { code?: string }).code ?? 'unclassified-error'
        }
      })
    }

    const registrations = new Map<Handle, { remove: () => void; unload: () => Promise<void> }>()
    async function apply(change: Change) {
      if (change.active) {
        let remove: (() => void) | undefined
        const fiber = await ctx.plugin({
          inject: ['sandboxPolicy'],
          apply(scope: Context) {
            remove = scope.sandboxPolicy.registerWritableRoot(sessions[change.owner], pathOf('extra'))
          },
        })
        if (remove === undefined) throw new Error('Grant plugin did not register its writable root')
        registrations.set(change.handle, { remove, unload: () => fiber.dispose() })
      } else {
        const registration = registrations.get(change.handle)
        if (registration === undefined) throw new Error('Scheduled revocation has no registration')
        if (input.revocation === 'explicit') await registration.remove()
        else await registration.unload()
        registrations.delete(change.handle)
      }
    }

    const snapshot = async () => {
      const restored = Session.create(owner.id, owner.snapshotEvents(), owner.header)
      const observations = []
      for (const agent of [a, b, agentFor(restored, restoredScope), undefined]) {
        observations.push(await observeLive(agent))
      }
      return observations
    }

    const before = resolve(owner)
    const steps = [await snapshot()]
    await apply({ owner: input.owner, handle: 'primary', active: true })
    const granted = resolve(owner)
    const beforeWhileGranted = await observeRetained(before)
    steps.push(await snapshot())
    for (const change of changes(input)) {
      await apply(change)
      steps.push(await snapshot())
    }
    return { steps, retained: [beforeWhileGranted, await observeRetained(before), await observeRetained(granted)] }
  } finally {
    try {
      await ctx.fiber.dispose()
    } finally {
      await rm(fixture, { recursive: true, force: true })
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
