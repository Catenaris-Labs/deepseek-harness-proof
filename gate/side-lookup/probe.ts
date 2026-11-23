/**
 * smh probe for the side check: the registry changes between a call's
 * preparation and its execution.
 *
 * One model call `echo` goes through the real `ctx.tools.execute()` with the
 * native executor and an Agent scope. Version v1 of `echo` is registered
 * globally. At stage `when`, the probe changes the registry:
 * - `replace`: dispose v1 and register v2 globally (same name);
 * - `shadow`: register v2 in the Agent's scope;
 * - `remove`: dispose v1.
 * With `withToolSet`, the batch carries the step snapshot from
 * `ctx.tools.resolve()` taken before the call, as AgentLoop does.
 *
 * Translations (ground rule 4): `ran` is the version whose body executed;
 * `renderedBy` is the version prefix of the first text block of a successful
 * result (each version renders `<version>:<value>`).
 */
import { Context } from '@deepseek-ai/cordis'
import { brandString } from '@deepseek-ai/dsh-brand'
import LlmRuntime, { type ToolCallId } from '@deepseek-ai/dsh-llm'
import SessionStore, { Session, type SessionId } from '@deepseek-ai/dsh-session'
import SessionProjectionRegistry from '@deepseek-ai/dsh-session-projection'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import AgentRegistry, { type Agent } from '@deepseek-ai/dsh-agent'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import ToolRuntime, { defineTool } from '@deepseek-ai/dsh-tools'
import * as NativeToolExecutor from '@deepseek-ai/dsh-tool-executor-native'
import { createScope, type Scope } from '@deepseek-ai/dsh-scope'

interface Input {
  withToolSet: boolean
  change: 'none' | 'replace' | 'shadow' | 'remove'
  when: 'pre' | 'guard' | 'wrapper' | 'body'
}

async function runCase(input: Input) {
  const ctx = new Context()
  await ctx.plugin(LlmRuntime)
  await ctx.plugin(SessionStore)
  await ctx.plugin(SessionProjectionRegistry)
  await ctx.plugin(SystemPrompt)
  await ctx.plugin(ToolRuntime)
  await ctx.plugin(NativeToolExecutor)
  await ctx.plugin(AgentRegistry)
  await ctx.plugin(AgentLoop, { agents: [] })

  const session = Session.create(brandString<SessionId>('probe-agent'))
  session.append('turn/start', { turn: 1 })
  const agent = { ctx, id: brandString<SessionId>('probe-agent'), session } as unknown as Agent
  let scope!: Scope
  await ctx.plugin({
    name: 'probe-agent-scope',
    inject: ['tools', 'systemPrompt'],
    apply(inner: Context) { scope = createScope(inner, agent) },
  })

  let ran: string | null = null
  const version = (v: string) => defineTool({
    name: 'echo',
    description: `echo ${v}`,
    parameters: {},
    output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: `${v}:${value}` }] },
    async execute() {
      ran = v
      if (v === 'v1') act('body')
      return 'out'
    },
  })
  const disposeV1 = ctx.tools.register(version('v1'))
  let changed = false
  function act(stage: Input['when']): void {
    if (changed || stage !== input.when) return
    changed = true
    switch (input.change) {
      case 'none': return
      case 'replace': disposeV1(); ctx.tools.register(version('v2')); return
      case 'shadow': scope.ctx.tools.register(version('v2')); return
      case 'remove': disposeV1(); return
    }
  }
  ctx.on('tools/pre-execute', async (_exec, next) => { act('pre'); return next() })
  ctx.tools.guard(() => { act('guard'); return undefined })
  ctx.on('tools/execute', async (_exec, next) => { act('wrapper'); return next() })

  const toolSet = input.withToolSet
    ? await ctx.tools.resolve({ agent, modelSelection: {} as never, signal: new AbortController().signal })
    : undefined
  const batch = await ctx.tools.execute({
    calls: [{ type: 'tool-call', id: brandString<ToolCallId>('c1'), name: 'echo', arguments: '{}' }],
    signal: new AbortController().signal,
    agent,
    ...toolSet === undefined ? {} : { toolSet },
  })
  const result = batch.results[0]?.result
  if (result === undefined) throw new Error('executor returned no result')
  await ctx.fiber.dispose()
  const first = result.content[0]
  return {
    ran,
    isError: result.isError,
    code: result.error?.info?.code ?? null,
    renderedBy: !result.isError && first?.type === 'text' ? first.text.split(':')[0] : null,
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
