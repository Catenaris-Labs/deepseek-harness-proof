// Observe inert native calls through the production preparation, dispatch and
// completion stages. Registration and policy decisions are fixture inputs.
import assert from 'node:assert/strict'
import { Context } from '../../upstream/vendor/cordis/lib/index.js'
import SystemPrompt from '../../upstream/packages/core/system-prompt/src/index.ts'
import Tools, { defineTool } from '../../upstream/packages/core/tools/src/index.ts'
import { ToolExecutionPipeline } from '../../upstream/packages/core/tools/src/pipeline.ts'
import { compareInputs } from './compare-predictions.mjs'

async function exercise(id, session, grant, atPolicy) {
  const ctx = new Context()
  try {
    await ctx.plugin(SystemPrompt)
    await ctx.plugin(Tools)
    const visits = []
    const agent = { session: { id: session } }
    const toolSet = {}
    let token
    function see(stage, e) {
      if (stage === 'policy') token = e.token
      visits.push({
        stage, identity: {
          callId: e.callId, rootCallId: e.rootCallId,
          agent: Number(e.agent === agent), session: e.agent?.session.id, toolSet: Number(e.toolSet === toolSet),
          token: Number(e.token === token && token !== undefined), parent: e.parent ?? null, name: e.name
        }
      })
    }
    const probe = defineTool({
      name: 'probe', description: 'Observe the supplied scope', parameters: {},
      output: { schema: { type: 'string' }, render: (_args, v) => [{ type: 'text', text: v }] },
      async execute(_args, e) { see('body', e); return 'fixture' }
    })
    ctx.on('tools/pre-execute', async (e, next) => {
      see('policy', e)
      return atPolicy && !grant ? { kind: 'deny', reason: 'fixture' } : next()
    })
    ctx.tools.guard(e => { see('guard', e); return !atPolicy && !grant ? 'fixture' : undefined })
    ctx.on('tools/execute', async (e, next) => { see('wrapper', e); return next() })
    ctx.on('tools/post-execute', async (e, _result, next) => { see('post', e); return next() })
    ctx.on('tools/result', e => see('result', e))
    const pipeline = new ToolExecutionPipeline(ctx, { get: name => name === probe.name ? probe : undefined })
    const p = await pipeline.prepare({ name: 'probe', callId: id, agent, toolSet, arguments: {}, signal: new AbortController().signal })
    const settled = await pipeline.complete(p.exec, p.kind === 'dispatch' ? await pipeline.dispatch(p.exec) : p)
    assert.equal(!!settled.isError, !grant)
    if (grant) assert.deepStrictEqual(settled.content, [{ type: 'text', text: 'fixture' }])
    return visits
  } finally { await ctx.fiber.dispose() }
}
const inputs = ['first', 'second'].flatMap(id => ['A', 'B'].flatMap(label => [true, false].map(allow => ({ id, label, allow }))))
await compareInputs(new URL('../../lean/properties/gate/unit26-call-identity/.lake/build/bin/unit26-judge', import.meta.url), '--visits',
  inputs, async ({ id, label, allow }) => (await exercise(id, label, allow, false)).filter(v => v.stage !== 'post'))
await compareInputs(new URL('../../lean/properties/gate/unit37-hook-identity/.lake/build/bin/unit37-judge', import.meta.url), '--ordinary',
  inputs.map(({ id, label, allow }) => ({ id, session: label, granted: allow })), async ({ id, session, granted }) =>
  (await exercise(id, session, granted, true)).map(({ stage, identity: i }) => {
    if (!(i.agent && i.toolSet && i.token)) throw Error('identity changed at ' + stage)
    return [stage, [i.session, i.callId]]
  }))
