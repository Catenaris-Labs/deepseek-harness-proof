// Independent running calls in one real pipeline, deliberately sharing their
// call ID. The actual agent manager and parent inbox are exercised by the Web suite.
import assert from 'node:assert/strict'
import { Context } from '../../../upstream/vendor/cordis/lib/index.js'
import SystemPrompt from '../../../upstream/packages/core/system-prompt/src/index.ts'
import Tools, { defineTool } from '../../../upstream/packages/core/tools/src/index.ts'
import { ToolExecutionPipeline } from '../../../upstream/packages/core/tools/src/pipeline.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

async function observe(ops) {
  const ctx = new Context()
  const labels = ['A', 'B']
  const calls = new Map(labels.map(id => [id, {
    agent: { session: { id } }, stop: new AbortController(),
    result: Promise.withResolvers(), entered: Promise.withResolvers()
  }]))
  const notices = []
  try {
    await ctx.plugin(SystemPrompt)
    await ctx.plugin(Tools)
    const tool = defineTool({
      name: 'probe', description: 'Return an input marker', parameters: {},
      output: { schema: { type: 'string' }, render: (_arg, text) => [{ type: 'text', text }] },
      async execute(_args, e) {
        const c = calls.get(e.agent.session.id)
        c.entered.resolve()
        return c.result.promise
      }
    })
    const pipeline = new ToolExecutionPipeline(ctx, { get: () => tool })
    ctx.on('tools/result', (e, result) => {
      assert.equal(e.callId, 'shared')
      const aborted = result.isError
      if (aborted) assert.equal(result.error.info.code, 'ABORTED')
      notices.push({
        sender: e.agent.session.id, reason: aborted ? 'aborted' : 'completed',
        values: result.content.flatMap(c => c.type === 'text' && c.text.startsWith('VALUE_') ? [c.text] : [])
      })
    })
    for (const c of calls.values()) {
      c.task = (async () => {
        const p = await pipeline.prepare({ name: 'probe', agent: c.agent, signal: c.stop.signal, callId: 'shared', arguments: {} })
        assert.equal(p.kind, 'dispatch')
        return pipeline.complete(p.exec, await pipeline.dispatch(p.exec))
      })()
      await Promise.race([c.entered.promise, c.task.then(() => { throw Error('body was skipped') })])
    }
    const rows = []
    for (const { label, action, value } of ops) {
      const c = calls.get(label)
      if (action === 'stop') c.stop.abort()
      else { c.result.resolve(value); await c.task }
      rows.push([...notices])
    }
    return rows
  } finally {
    for (const c of calls.values()) c.result.resolve('cleanup')
    try { await Promise.all([...calls.values()].map(c => c.task)) } finally { await ctx.fiber.dispose() }
  }
}
const inputs = []
for (const [first, last] of [['A', 'B'], ['B', 'A']]) {
  const finish = label => ({ label, action: 'finish', value: 'VALUE_' + label })
  const completions = [finish(first), finish(last)]
  inputs.push(completions)
  for (const label of ['A', 'B']) for (const i of [0, 1, 2]) {
    const stopped = completions.toSpliced(i, 0, { label, action: 'stop', value: '' })
    inputs.push(stopped, stopped.toSpliced(i + 1, 0, { label, action: 'stop', value: '' }))
  }
}
await compareInputs(new URL('../../../lean/properties/agents/unit29-sibling-cancel/.lake/build/bin/unit29-judge', import.meta.url), '--siblings', inputs, observe)
