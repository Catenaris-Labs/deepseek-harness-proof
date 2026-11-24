// Staged in the selected baseline's agent-loop/tests directory for real package resolution.
import assert from 'node:assert/strict'
import { Context } from '@deepseek-ai/cordis'
import LlmRuntime, { createUserMessage } from '@deepseek-ai/dsh-llm'
import SessionStore from '@deepseek-ai/dsh-session'
import SessionProjectionRegistry from '@deepseek-ai/dsh-session-projection'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import ToolRuntime from '@deepseek-ai/dsh-tools'
import * as NativeToolExecutor from '@deepseek-ai/dsh-tool-executor-native'
import AgentRegistry from '@deepseek-ai/dsh-agent'
import AgentLoop from '@deepseek-ai/dsh-agent-loop'
import { defineContentToolFixture } from '@deepseek-ai/dsh-tool-testkit'
import { MockAdapter, textResponse, toolCallResponse } from './mock-adapter.ts'
import { assertV4LifecycleRelationships } from '../../../session/session-format-v3-to-v4/src/relationships.ts'

async function run(ids) {
  const calls = ids.flatMap((id, i) => toolCallResponse(id, 'probe', {}).filter(
    c => c.type !== 'finish' && c.type !== 'usage').map(c => ({ ...c, index: i })))
  const adapter = new MockAdapter([ids.length ? [...calls, { type: 'finish', reason: { kind: 'tool-calls' } }] :
    textResponse('done'), textResponse('done')])
  const ctx = new Context()
  try {
    for (const plugin of [LlmRuntime, SessionStore, SessionProjectionRegistry, SystemPrompt, ToolRuntime,
      NativeToolExecutor, AgentRegistry]) await ctx.plugin(plugin)
    await ctx.plugin(AgentLoop, { agents: [] })
    ctx.llm.registerAdapter(['mock'], adapter)
    const bodies = []
    ctx.tools.register(defineContentToolFixture({ name: 'probe', description: 'Record its call ID.', parameters: {},
      async execute(_, exec) { bodies.push(exec.callId); return [{type: 'text', text: 'ok'}] } }))
    const agent = await ctx.agentLoop.create('cert', { provider: 'mock', model: 'mock' })
    const idle = new Promise(resolve => {
      const dispose = ctx.on('agent/status', e => {
        if (e.agent === agent && e.status === 'idle') { dispose(); resolve() }
      })
    })
    agent.followup(createUserMessage({ content: [{ type: 'text', text: 'run' }], source: {kind:'user'} }))
    await idle
    const events = agent.session.ownEvents()
    const declarations = events.flatMap(e => e.type === 'assistant/message' ?
      e.data.message.content.filter(b => b.type === 'tool-call').map(b => b.id) : [])
    const results = events.filter(e => e.type === 'tool/result').map(e => e.data.message.toolCallId)
    const ends = events.filter(e => e.type === 'turn/end').map(e => e.data.reason)
    assert.equal(ends.length, 1)
    let readable = true
    try { assertV4LifecycleRelationships({events}, new Set(events.map(e => e.type))) }
    catch (err) { if (!/repeats advertised tool call/u.test(err.message)) throw err; readable = false }
    return { bodies, declarations, results, readable,
      end: ends[0].kind === 'error' ? ends[0].error.code : ends[0].kind }
  } finally { await ctx.fiber.dispose() }
}
let layer = [[]]
for (let length = 0; length <= 3; length++) {
  for (const input of layer) console.log(JSON.stringify({input, output: await run(input)}))
  layer = layer.flatMap(word => ['a','b','c'].map(id => [...word,id]))
}
