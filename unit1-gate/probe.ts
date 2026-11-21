/**
 * smh probe for unit 1: one tool call through the real `ctx.tools.execute()`
 * (native executor -> executeToolBatch -> ToolExecutionPipeline).
 *
 * Every external factor is a stub driven by the case input; the probe holds no
 * gate logic. Translations it performs (stated per ground rule 4):
 * - `deniedBy`: guard i denies with the reason `guard <i>`; the probe reads the
 *   index back from `error.message`. Any other message gives null.
 * - `code` / `name`: `error.info.code` / `error.info.name`, or null when absent.
 * Each case builds a fresh Context, so cases do not share state.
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
import * as NativeToolExecutor from '@deepseek-ai/dsh-tool-executor-native'

type Pre = 'next' | 'allow' | 'deny' | 'cancel' | 'ask'
type Abort = 'none' | 'entry' | 'pre' | 'approval' | 'wrapper' | 'body' | 'after'

interface Input {
  tool: 'echo' | 'ghost'
  pre: Pre
  approval: ApprovalOutcome | null
  hasAgent: boolean
  guards: boolean[]
  abort: Abort
  wrapper: 'next' | 'short'
}

interface Output {
  runs: boolean
  asked: boolean
  guardsCalled: number
  isError: boolean
  code: string | null
  name: string | null
  deniedBy: number | null
}

function fakeAgent(): Agent {
  const session = Session.create(brandString<SessionId>('probe-agent'))
  session.append('turn/start', { turn: 1 })
  return { session } as unknown as Agent
}

async function runCase(input: Input): Promise<Output> {
  const ctx = new Context()
  await ctx.plugin(LlmRuntime)
  await ctx.plugin(SessionStore)
  await ctx.plugin(SessionProjectionRegistry)
  await ctx.plugin(SystemPrompt)
  await ctx.plugin(ToolRuntime)
  await ctx.plugin(NativeToolExecutor)
  await ctx.plugin(AgentRegistry)
  await ctx.plugin(AgentLoop, { agents: [] })
  if (input.approval !== null) await ctx.plugin(ApprovalService)

  const controller = new AbortController()
  const abortAt = (stage: Abort): void => {
    if (input.abort === stage) controller.abort(`abort at ${stage}`)
  }

  let runs = false
  let asked = false
  let guardsCalled = 0

  ctx.tools.register(defineTool({
    name: 'echo',
    description: 'probe tool',
    parameters: {},
    output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
    async execute() {
      runs = true
      abortAt('body')
      return 'body'
    },
  }))

  input.guards.forEach((denies, i) => {
    ctx.tools.guard(() => {
      guardsCalled += 1
      return denies ? `guard ${i}` : undefined
    })
  })

  ctx.on('tools/pre-execute', async (_exec, next): Promise<PreToolDecision> => {
    abortAt('pre')
    switch (input.pre) {
      case 'next': return next()
      case 'allow': return { kind: 'allow' }
      case 'deny': return { kind: 'deny', reason: 'policy deny', info: { name: 'PolicyDenied', code: 'POLICY_DENIED' } }
      case 'cancel': return { kind: 'cancel' }
      case 'ask': return { kind: 'ask' }
    }
  })

  if (input.approval !== null) {
    const answer = input.approval
    ctx.on('approval/request', () => {
      asked = true
      abortAt('approval')
      return Promise.resolve<ApprovalOutcome>(answer)
    })
  }

  ctx.on('tools/execute', async (_exec, next) => {
    abortAt('wrapper')
    const result = input.wrapper === 'next'
      ? await next()
      : { isError: false as const, value: 'wrapper', content: [{ type: 'text' as const, text: 'wrapper' }] }
    abortAt('after')
    return result
  })

  abortAt('entry')
  const agent = input.hasAgent ? fakeAgent() : undefined
  const batch = await ctx.tools.execute({
    calls: [{ type: 'tool-call', id: brandString<ToolCallId>('c1'), name: input.tool, arguments: '{}' }],
    signal: controller.signal,
    ...agent === undefined ? {} : { agent },
  })
  const result = batch.results[0]?.result
  if (result === undefined) throw new Error('executor returned no result')
  await ctx.fiber.dispose()

  const info = result.error?.info
  const match = /^guard (\d+)$/.exec(result.error?.message ?? '')
  return {
    runs,
    asked,
    guardsCalled,
    isError: result.isError,
    code: info?.code ?? null,
    name: info?.name ?? null,
    deniedBy: match ? Number(match[1]) : null,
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
