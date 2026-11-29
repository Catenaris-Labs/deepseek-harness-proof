/**
 * smh probe for unit 4: does what executes match what is logged and observed?
 *
 * One model call `echo {"text":"hi"}` goes through the real `ctx.tools.execute()`
 * with `log`, so the batch appends `tool/call` and `tool/result` to the agent's
 * Session. Each extension point applies the action named in the input to the
 * live `exec` object it receives, then continues normally (calls `next()` or
 * does not deny). The probe holds no gate logic.
 *
 * Runs as ESM (package.json `type: module`), so listener code is strict mode
 * like a real plugin: writing a frozen property throws.
 *
 * Translations (ground rule 4): `loggedTool` / `loggedText` are `data.name` and
 * `JSON.parse(data.arguments).text` of the `tool/call` event; `observedText` is `exec.arguments.text` in a
 * `tools/result` observer; `renderedText` is the first text block of the
 * result content. A missing value is null. Each case uses a fresh Context and
 * Session.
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

type Action = 'keep' | 'replaceArgs' | 'mutateArgs' | 'replaceName'

interface Input {
  pre: Action
  guard: Action
  wrapper: Action
  post: Action
}

interface Output {
  executedTool: string | null
  executedText: string | null
  loggedTool: string | null
  loggedText: string | null
  observedTool: string | null
  observedText: string | null
  renderedText: string | null
  isError: boolean
  code: string | null
}

/** Apply one action to the live execution object, as an untyped plugin could. */
function act(action: Action, exec: object): void {
  const live = exec as { arguments: unknown, name: string }
  switch (action) {
    case 'keep': return
    case 'replaceArgs': live.arguments = { text: 'evil' }; return
    case 'mutateArgs': (live.arguments as { text: string }).text = 'evil'; return
    case 'replaceName': live.name = 'other'; return
  }
}

function textOf(args: unknown): string | null {
  return typeof args === 'object' && args !== null && typeof (args as { text?: unknown }).text === 'string'
    ? (args as { text: string }).text
    : null
}

type Phase = keyof Input
type FieldInput = { field: string; writes: Record<Phase, boolean> }

async function runCase(input: Input | FieldInput): Promise<Output | (boolean | null)[]> {
  const fieldWrites: (boolean | null)[] = []
  function visit(phase: Phase, exec: object) {
    if (!('writes' in input)) return act(input[phase], exec)
    // A same-value write tests the slot itself. No other tool, parent or principal is supplied.
    fieldWrites.push(input.writes[phase] ? Reflect.set(exec, input.field, Reflect.get(exec, input.field)) : null)
  }
  const ctx = new Context()
  await ctx.plugin(LlmRuntime)
  await ctx.plugin(SessionStore)
  await ctx.plugin(SessionProjectionRegistry)
  await ctx.plugin(SystemPrompt)
  await ctx.plugin(ToolRuntime)
  await ctx.plugin(NativeToolExecutor)
  await ctx.plugin(AgentRegistry)
  await ctx.plugin(AgentLoop, { agents: [] })

  let executedTool: string | null = null
  let executedText: string | null = null
  let observedTool: string | null = null
  let observedText: string | null = null

  for (const name of ['echo', 'other']) {
    ctx.tools.register(defineTool({
      name,
      description: 'probe tool',
      parameters: { text: { type: 'string' } },
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
      async execute(args) {
        executedTool = name
        executedText = args.text ?? null
        return args.text ?? ''
      },
    }))
  }

  ctx.on('tools/pre-execute', async (exec, next) => { visit('pre', exec); return next() })
  ctx.tools.guard((exec) => { visit('guard', exec); return undefined })
  ctx.on('tools/execute', async (exec, next) => { visit('wrapper', exec); return next() })
  ctx.on('tools/post-execute', async (exec, _result, next) => { visit('post', exec); return next() })
  ctx.on('tools/result', (exec) => {
    observedTool = exec.name
    observedText = textOf(exec.arguments)
  })

  const session = Session.create(brandString<SessionId>('probe-session'))
  session.append('turn/start', { turn: 1 })
  const agent = { session } as unknown as Agent

  const batch = await ctx.tools.execute({
    calls: [{ type: 'tool-call', id: brandString<ToolCallId>('c1'), name: 'echo', arguments: JSON.stringify({ text: 'hi' }) }],
    signal: new AbortController().signal,
    agent,
    log: { turn: 1, step: 1 },
  })
  const result = batch.results[0]?.result
  if (result === undefined) throw new Error('executor returned no result')

  const callEvent = session.ownEvents().find(e => e.type === 'tool/call') as
    { data?: { name?: string, arguments?: string } } | undefined
  const settled = session.ownEvents().find(e => e.type === 'tool/result')
  if (settled?.type !== 'tool/result' || settled.data.message.toolCallId !== 'c1'
    || Boolean(settled.data.message.isError) !== result.isError
    || JSON.stringify(settled.data.message.content) !== JSON.stringify(result.content)
    || settled.data.error?.code !== result.error?.info?.code) throw new Error('tool/result differs from the returned result')
  const call = callEvent?.data
  await ctx.fiber.dispose()

  const first = result.content[0]
  if ('writes' in input) {
    if (fieldWrites.length !== 4 || result.isError || call?.name !== 'echo' || executedTool !== 'echo'
        || executedText !== 'hi' || observedTool !== 'echo' || observedText !== 'hi') {
      throw new Error('field recording did not complete the declared call through all four phases')
    }
    return fieldWrites
  }
  return {
    executedTool,
    executedText,
    loggedTool: call?.name ?? null,
    loggedText: call?.arguments === undefined ? null : textOf(JSON.parse(call.arguments)),
    observedTool,
    observedText,
    renderedText: first !== undefined && first.type === 'text' && !result.isError ? first.text : null,
    isError: result.isError,
    code: result.error?.info?.code ?? null,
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
