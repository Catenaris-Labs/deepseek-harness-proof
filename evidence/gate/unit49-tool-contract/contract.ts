import { createScope } from '@deepseek-ai/dsh-scope'
import { compareInputs } from '../../shared/compare-predictions.mjs'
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

type Input = {
  hide: boolean
  grant: boolean
  guardDenies: boolean
  short: boolean
}

async function exercise(input: Input) {
  const ctx = new Context()
  try {
    await ctx.plugin(LlmRuntime)
    await ctx.plugin(SessionStore)
    await ctx.plugin(SessionProjectionRegistry)
    await ctx.plugin(SystemPrompt)
    await ctx.plugin(ToolRuntime)
    await ctx.plugin(NativeToolExecutor)
    await ctx.plugin(AgentRegistry)
    await ctx.plugin(AgentLoop, { agents: [] })
    await ctx.plugin(ApprovalService)

    const session = Session.create(brandString<SessionId>('contract-session'))
    session.append('turn/start', { turn: 1 })
    const agent = { session } as Agent
    const seen: string[] = []
    ctx.tools.register(defineTool({
      name: 'x', description: 'Contract fixture', parameters: {},
      output: { schema: { type: 'string' }, render: () => [] },
      async execute() {
        seen.push('body')
        return 'ok'
      },
    }))
    if (input.hide) {
      await ctx.plugin({
        name: 'limit-list', inject: ['tools'],
        apply(c: Context) { createScope(c, agent).ctx.tools.restrict({ allow: [] }) },
      })
    }
    if (!ctx.tools.definitions(agent).some(tool => tool.name === 'x')) return ['hidden']
    seen.push('listed')

    ctx.on('tools/pre-execute', async (): Promise<PreToolDecision> => {
      seen.push('prepare')
      return { kind: 'ask' }
    })
    ctx.on('approval/request', async (): Promise<ApprovalOutcome> => {
      seen.push('approval')
      return input.grant ? 'allowed-once' : 'rejected'
    })
    ctx.tools.guard(() => {
      seen.push('guard')
      return input.guardDenies ? 'fixture' : undefined
    })
    ctx.on('tools/execute', async (_exec, next) => {
      seen.push('wrapper')
      return input.short ? { isError: false as const, value: 'short', content: [] } : next()
    })
    const batch = await ctx.tools.execute({
      agent, signal: new AbortController().signal,
      calls: [{ type: 'tool-call', id: brandString<ToolCallId>('contract'), name: 'x', arguments: '{}' }],
    })
    seen.push(batch.results[0]!.result.isError ? 'error' : 'success')
    return seen
  } finally {
    await ctx.fiber.dispose()
  }
}

const flags = [false, true]
const cases = flags.flatMap(hide => flags.flatMap(grant =>
  flags.flatMap(guardDenies => flags.map(short => ({ hide, grant, guardDenies, short })))))
compareInputs(new URL('../../../lean/properties/gate/unit49-tool-contract/.lake/build/bin/unit49-judge', import.meta.url), '--contract', cases, exercise)
  .catch(error => { console.error(error); process.exitCode = 1 })
