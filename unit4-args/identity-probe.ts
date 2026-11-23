// Observe ordinary calls only. PTC uses the production binding bridge and a
// scripted evaluator to submit the selected argument object.
import { Context } from '@deepseek-ai/cordis'
import { brandString } from '@deepseek-ai/dsh-brand'
import LlmRuntime, { type ToolCallId } from '@deepseek-ai/dsh-llm'
import SessionStore, { Session, type SessionId } from '@deepseek-ai/dsh-session'
import SessionProjectionRegistry from '@deepseek-ai/dsh-session-projection'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import AgentRegistry, { type Agent } from '@deepseek-ai/dsh-agent'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import ToolRuntime, { defineTool, type ToolExecution } from '@deepseek-ai/dsh-tools'
import { NativeToolExecutor } from '@deepseek-ai/dsh-tool-executor-native'
import { PtcExecutor } from '@deepseek-ai/dsh-tool-executor-ptc'
import { PtcRuntime, type PtcRunRequest, type PtcRunResult, type PtcRunSpec } from '@deepseek-ai/dsh-ptc-runtime'
import { provideWorkingDirectoryFixture } from '@deepseek-ai/dsh-agent-loop-testkit'
import { createInterface } from 'node:readline'

type Input = { nested: boolean; callId: string; argument: string | number | null }
class ScriptRuntime extends PtcRuntime {
  readonly language = 'typescript'
  readonly isolation = 'fixture'
  value: Input['argument'] = ''
  resolve(request: PtcRunRequest): PtcRunSpec {
    return { ...request, cwd: process.cwd(), timeoutMs: 1000 }
  }
  async run(request: PtcRunRequest): Promise<PtcRunResult> {
    try {
      await request.bindings![0]!.functions.echo!({ text: this.value })
    } catch (error) {
      // Invalid arguments reject the binding. Check the child's own failure log below.
      if (typeof this.value === 'string') throw error
    }
    return { output: [] }
  }
}

async function observe(i: Input) {
  const ctx = new Context()
  try {
    const value = i.argument
    const textOf = (args: unknown) => {
      return (args as { text?: unknown } | undefined)?.text
    }
    provideWorkingDirectoryFixture(ctx)
    await ctx.plugin(LlmRuntime)
    await ctx.plugin(SessionStore)
    await ctx.plugin(SessionProjectionRegistry)
    await ctx.plugin(SystemPrompt)
    await ctx.plugin(ToolRuntime)
    await ctx.plugin(AgentRegistry)
    await ctx.plugin(AgentLoop, { agents: [] })
    if (i.nested) {
      await ctx.plugin(ScriptRuntime)
      const runtime = ctx.ptcRuntime as ScriptRuntime
      runtime.value = value
      ctx.tools.setExecutor(new PtcExecutor(ctx))
    } else {
      ctx.tools.setExecutor(new NativeToolExecutor(ctx))
    }
    const session = Session.create(brandString<SessionId>('identity'))
    session.append('turn/start', { turn: 1 })
    const agent = { ctx, session, id: session.id } as Agent
    const signal = new AbortController().signal
    const visits: object[] = []
    let outerToken: ToolExecution['token'] | undefined
    function see(stage: string, e: ToolExecution, args: unknown) {
      if (e.name !== 'echo') return
      visits.push({
        stage, callId: e.callId, root: e.rootCallId, name: e.name,
        text: textOf(args), schemaName: e.schema?.name ?? null,
        agent: e.agent === agent, toolSet: e.toolSet === toolSet,
        parentMatches: i.nested ? outerToken !== undefined && e.parent === outerToken : e.parent === undefined,
      })
    }
    ctx.tools.register(defineTool({
      name: 'echo',
      description: 'Return the supplied text.',
      parameters: { text: { type: 'string', required: true, description: 'text' } },
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: String(value) }] },
      async execute(args, e) {
        see('body', e, args)
        return args.text
      },
    }))
    const toolSet = await ctx.tools.resolve({ agent, signal, modelSelection: {} as never })
    ctx.on('tools/pre-execute', (e, next) => {
      if (e.name === 'run_code') outerToken = e.token
      see('policy', e, e.arguments)
      return next()
    })
    ctx.on('tools/result', e => {
      see('result', e, e.arguments)
      return undefined
    })
    const args = i.nested ? { description: 'identity test', code: 'fixture' } : { text: value }
    const batch = await ctx.tools.execute({
      agent, toolSet, signal, log: { turn: 1, step: 1 },
      calls: [{
        type: 'tool-call', id: brandString<ToolCallId>(i.callId),
        name: i.nested ? 'run_code' : 'echo', arguments: JSON.stringify(args),
      }],
    })
    const audit = []
    const auditLineage = []
    for (const event of session.ownEvents()) {
      if (!i.nested && event.type === 'tool/call') {
        audit.push({ id: event.data.callId, name: event.data.name, text: textOf(JSON.parse(event.data.arguments)) })
      } else if (i.nested && (event.type === 'tool/ptc-dispatch-start' || event.type === 'tool/ptc-dispatch')) {
        const d = event.data
        auditLineage.push([d.rootCallId, d.parentCallId, d.subCallId])
        audit.push({ id: d.subCallId, name: d.name, text: textOf(d.arguments) })
      }
    }
    const children = session.ownEvents().filter(e => e.type === 'tool/ptc-dispatch')
    const native = batch.results[0]!.result
    const child = children[0]?.data
    const success = i.nested ? children.length === 1 && !child?.isError : !native.isError
    const errorCode = (i.nested ? child?.error?.code : native.error?.info?.code) ?? null
    return { visits, audit, auditLineage, success, errorCode }
  } finally { await ctx.fiber.dispose() }
}
for await (const line of createInterface({ input: process.stdin })) {
  const { id, input } = JSON.parse(line)
  try {
    process.stdout.write(JSON.stringify({ id, output: await observe(input) }) + '\n')
  } catch (error) {
    process.stdout.write(JSON.stringify({ id, error: String(error) }) + '\n')
  }
}
