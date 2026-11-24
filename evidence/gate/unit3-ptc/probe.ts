/**
 * smh probe for unit 3: tool calls under the PTC executor.
 *
 * One model call goes through the real `ctx.tools.execute()` with the real
 * `PtcExecutor` mounted, a step snapshot from `ctx.tools.resolve()`, and an
 * Agent whose scope can restrict tools. A `run_code` program runs in a
 * scripted runtime double (the same `PtcRuntime` service definition the
 * upstream `ptc.spec.ts` FakeRuntime implements): it calls the bindings named
 * in `program` in order, catching each failure. The probe holds no gate logic.
 *
 * Translations (ground rule 4):
 * - `subs[k].status`: `unbound` when the program's `tools` namespace has no
 *   function of that name, `error` when the call rejected, else `ok`;
 * - `policySaw` / `guardSaw` / `asked`: the call name each listener received,
 *   with `*` when the execution has a `parent` (a sub-call); `asked` reads the
 *   approval request's `toolName` and marks it from the execution the policy
 *   listener saw last;
 * - `starts` / `settles`: the `name` (and `error.code`) of the Agent's
 *   `tool/ptc-dispatch-start` / `tool/ptc-dispatch` events;
 * - `midway` acts between the first and second program call: `hideEcho`
 *   restricts `echo` through the Agent's scope, `shadowEcho` registers another
 *   `echo` in the Agent's scope (a same-name replacement), `abort` aborts the
 *   outer signal;
 * - the runtime reports `abort` when the run signal is aborted at its end.
 */
import { Context } from '@deepseek-ai/cordis'
import { brandString } from '@deepseek-ai/dsh-brand'
import LlmRuntime, { type ToolCallId } from '@deepseek-ai/dsh-llm'
import SessionStore, { Session, type SessionId } from '@deepseek-ai/dsh-session'
import SessionProjectionRegistry from '@deepseek-ai/dsh-session-projection'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import AgentRegistry, { type Agent } from '@deepseek-ai/dsh-agent'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import ApprovalService, { type ApprovalOutcome } from '@deepseek-ai/dsh-user-approval'
import ToolRuntime, { defineTool, type PreToolDecision } from '@deepseek-ai/dsh-tools'
import { PtcExecutor } from '@deepseek-ai/dsh-tool-executor-ptc'
import { PtcRuntime, type PtcRunRequest, type PtcRunResult, type PtcRunSpec } from '@deepseek-ai/dsh-ptc-runtime'
import { createScope, type Scope } from '@deepseek-ai/dsh-scope'
import { provideWorkingDirectoryFixture } from '@deepseek-ai/dsh-agent-loop-testkit'

type ProgramTool = 'echo' | 'secret' | 'ghost'

interface Input {
  direct: 'run_code' | 'echo' | 'ghost'
  program: ProgramTool[]
  secretHidden: boolean
  preEcho: 'next' | 'deny' | 'ask'
  preRunCode: 'next' | 'deny'
  approval: ApprovalOutcome
  guardEcho: boolean
  midway: 'none' | 'hideEcho' | 'shadowEcho' | 'abort'
}

interface Sub { status: 'unbound' | 'ok' | 'error', ran: boolean }

/** Scripted runtime double: `script` is set per case. */
class ScriptRuntime extends PtcRuntime {
  readonly language = 'typescript'
  readonly isolation = 'probe'
  script: (request: PtcRunRequest) => Promise<PtcRunResult> = () => Promise.resolve({ output: [] })
  resolve(request: PtcRunRequest): PtcRunSpec {
    return { ...request, cwd: request.cwd ?? process.cwd(), timeoutMs: request.timeoutMs ?? 120_000 }
  }
  run(request: PtcRunRequest): Promise<PtcRunResult> { return this.script(request) }
}

async function runCase(input: Input) {
  const ctx = new Context()
  provideWorkingDirectoryFixture(ctx)
  await ctx.plugin(LlmRuntime)
  await ctx.plugin(SessionStore)
  await ctx.plugin(SessionProjectionRegistry)
  await ctx.plugin(SystemPrompt)
  await ctx.plugin(ToolRuntime)
  await ctx.plugin(AgentRegistry)
  await ctx.plugin(AgentLoop, { agents: [] })
  await ctx.plugin(ApprovalService)
  ctx.tools.setExecutor(new PtcExecutor(ctx))
  await ctx.plugin(ScriptRuntime)
  const runtime = ctx.ptcRuntime as ScriptRuntime

  const session = Session.create(brandString<SessionId>('probe-agent'))
  session.append('turn/start', { turn: 1 })
  const agent = { ctx, id: brandString<SessionId>('probe-agent'), session } as unknown as Agent
  let scope!: Scope
  await ctx.plugin({
    name: 'probe-agent-scope',
    inject: ['tools', 'systemPrompt'],
    apply(inner: Context) { scope = createScope(inner, agent) },
  })

  const controller = new AbortController()
  const ran: string[] = []
  const policySaw: string[] = []
  const guardSaw: string[] = []
  const asked: string[] = []
  let lastPolicyNested = false
  const mark = (name: string, nested: boolean) => nested ? `${name}*` : name

  const probeTool = (name: string) => defineTool({
    name,
    description: 'probe tool',
    parameters: {},
    output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
    async execute() { ran.push(name); return name },
  })
  for (const name of ['echo', 'secret']) ctx.tools.register(probeTool(name))
  if (input.secretHidden) scope.ctx.tools.restrict({ deny: ['secret'] })

  ctx.on('tools/pre-execute', async (exec, next): Promise<PreToolDecision> => {
    const nested = exec.parent !== undefined
    policySaw.push(mark(exec.name, nested))
    lastPolicyNested = nested
    const decision = exec.name === 'echo' ? input.preEcho : exec.name === 'run_code' ? input.preRunCode : 'next'
    switch (decision) {
      case 'next': return next()
      case 'deny': return { kind: 'deny', reason: 'policy deny', info: { name: 'PolicyDenied', code: 'POLICY_DENIED' } }
      case 'ask': return { kind: 'ask' }
    }
  })
  ctx.tools.guard((exec) => {
    guardSaw.push(mark(exec.name, exec.parent !== undefined))
    return input.guardEcho && exec.name === 'echo' ? 'guard deny' : undefined
  })
  ctx.on('approval/request', (request) => {
    asked.push(mark(request.toolName, lastPolicyNested))
    return Promise.resolve<ApprovalOutcome>(input.approval)
  })

  let programRan = false
  const subs: Sub[] = []
  runtime.script = async (request) => {
    programRan = true
    const functions = request.bindings?.[0]?.functions ?? {}
    for (const [k, name] of input.program.entries()) {
      if (k === 1 && input.midway === 'hideEcho') scope.ctx.tools.restrict({ deny: ['echo'] })
      if (k === 1 && input.midway === 'shadowEcho') scope.ctx.tools.register(probeTool('echo'))
      if (k === 1 && input.midway === 'abort') controller.abort('probe abort')
      const before = ran.length
      const fn = functions[name]
      if (fn === undefined) { subs.push({ status: 'unbound', ran: false }); continue }
      let status: Sub['status'] = 'ok'
      try { await fn({}) } catch { status = 'error' }
      subs.push({ status, ran: ran.length > before })
    }
    return request.signal?.aborted
      ? { output: [], error: { kind: 'abort', message: 'aborted' } }
      : { output: [] }
  }

  const toolSet = await ctx.tools.resolve({
    agent,
    modelSelection: {} as never,
    signal: new AbortController().signal,
  })
  const args = input.direct === 'run_code' ? { code: 'probe', description: 'probe program' } : {}
  const batch = await ctx.tools.execute({
    calls: [{ type: 'tool-call', id: brandString<ToolCallId>('c1'), name: input.direct, arguments: JSON.stringify(args) }],
    signal: controller.signal,
    agent,
    toolSet,
  })
  const result = batch.results[0]?.result
  if (result === undefined) throw new Error('executor returned no result')
  const events = session.ownEvents() as unknown as { type: string, data: { name: string, error?: { code?: string } } }[]
  await ctx.fiber.dispose()

  return {
    isError: result.isError,
    code: result.error?.info?.code ?? null,
    programRan,
    subs,
    policySaw,
    guardSaw,
    asked,
    starts: events.filter(e => e.type === 'tool/ptc-dispatch-start').map(e => e.data.name),
    settles: events.filter(e => e.type === 'tool/ptc-dispatch').map(e => ({ name: e.data.name, code: e.data.error?.code ?? null })),
  }
}

let text = ''
process.stdin.setEncoding('utf8')
process.stdin.on('data', (chunk: string) => { text += chunk })
process.stdin.on('end', async () => {
  for (const line of text.split('\n')) {
    if (!line.trim()) continue
    const { id, input } = JSON.parse(line) as { id: number, input: Input }
    try {
      process.stdout.write(JSON.stringify({ id, output: await runCase(input) }) + '\n')
    } catch (e) {
      process.stdout.write(JSON.stringify({ id, error: `${(e as Error).name}: ${(e as Error).message}` }) + '\n')
    }
  }
})
