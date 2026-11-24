import assert from 'node:assert/strict'
import { Context } from '../../../upstream/vendor/cordis/lib/index.js'
import SystemPrompt from '../../../upstream/packages/core/system-prompt/lib/index.js'
import Tools, { defineTool } from '../../../upstream/packages/core/tools/lib/index.js'
import { executeToolFixture } from '../../../upstream/packages/test-support/tool-testkit/src/index.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

async function observe(input) {
  const ctx = new Context()
  const parents = []
  const visits = []
  try {
    await ctx.plugin(SystemPrompt)
    await ctx.plugin(Tools)
    const signal = new AbortController().signal
    const output = {schema: {type: 'string'}, render: () => []}
    ctx.tools.register(defineTool({name:'parent', description:'Capture a real execution token.', parameters:{}, output,
      async execute(_args, e) { parents.push(e.token); return 'ok' },
    }))
    ctx.tools.register(defineTool({name:'probe', description:'Observe the supplied parent and root.', parameters:{}, output,
      async execute(_args, e) { visits.push([e.parent, e.rootCallId]); return 'ok' },
    }))
    ctx.on('tools/pre-execute', (e, next) => {
      if (e.name === 'probe') visits.push([e.parent, e.rootCallId])
      return next()
    })
    for (const id of ['parent-a', 'parent-b']) {
      assert.equal((await executeToolFixture(ctx, {name:'parent', callId:id, arguments:{}, signal})).isError, false)
    }
    assert.equal(parents.length, 2)
    assert.notEqual(parents[0], parents[1])
    for (const {parent, root} of [{parent:0, root:'root-a'}, input]) {
      const result = await executeToolFixture(ctx, {name:'probe', callId:'probe', arguments:{}, signal,
        parent:parents[parent], rootCallId:root})
      assert.equal(result.isError, false)
    }
    assert.equal(visits.length, 4)
    const [original] = visits
    const actual = visits.at(-1)
    return {visits: visits.map(([token, root]) => [parents.indexOf(token), root]),
      sameLineage: original[0] === actual[0] && original[1] === actual[1]}
  } finally { await ctx.fiber.dispose() }
}

await compareInputs(new URL('../../../lean/properties/gate/unit49-tool-contract/.lake/build/bin/unit49-judge', import.meta.url), '--lineage',
  [0,1].flatMap(parent => ['root-a','root-b'].map(root => ({parent, root}))), observe)
