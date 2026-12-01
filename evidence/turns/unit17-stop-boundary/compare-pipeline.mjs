import { setImmediate as drain } from 'node:timers/promises'
import { Context } from '../../../upstream/vendor/cordis/lib/index.js'
import SystemPrompt from '../../../upstream/packages/core/system-prompt/src/index.ts'
import Tools, { defineTool } from '../../../upstream/packages/core/tools/src/index.ts'
import { executeToolFixture } from '../../../upstream/packages/test-support/tool-testkit/src/index.ts'
import { compareTrace } from '../../shared/compare-predictions.mjs'

const binary = new URL('../../../lean/properties/turns/unit17-stop-boundary/.lake/build/bin/unit17-judge', import.meta.url)
async function exercise(ops, check) {
  const ctx = new Context()
  const guard = Promise.withResolvers()
  const wrapper = Promise.withResolvers()
  const body = Promise.withResolvers()
  const stop = new AbortController()
  let entered = false
  let writes = 0
  let result = null
  let task
  try {
    await ctx.plugin(SystemPrompt)
    await ctx.plugin(Tools)
    ctx.tools.register(defineTool({ name: 'marker', description: 'Record a local effect.', parameters: {},
      output: { schema: { type: 'string' }, render: (_args, value) => [{ type: 'text', text: value }] },
      async execute() { writes++; await body.promise; return 'done' },
    }))
    ctx.on('tools/pre-execute', async (_input, next) => { await guard.promise; return next() })
    ctx.on('tools/execute', async (_input, next) => { entered = true; await wrapper.promise; return next() })
    task = executeToolFixture(ctx, { name: 'marker', callId: 'one', arguments: {}, signal: stop.signal })
      .then(r => { result = r.isError ? r.error.info?.code : 'ok' })
    await drain()
    for (const op of ops) {
      if (op === 'allow') guard.resolve()
      else if (op === 'enter') wrapper.resolve()
      else if (op === 'finish') body.resolve()
      else stop.abort()
      await drain()
      check(op, { wrapper: entered, writes, aborted: stop.signal.aborted, result })
    }
  } finally {
    guard.resolve(); wrapper.resolve(); body.resolve()
    try { await task } finally { await ctx.fiber.dispose() }
  }
}

const releases = ['allow', 'enter', 'finish']
const plans = [releases]
for (let first = 0; first <= releases.length; first++) {
  const once = releases.toSpliced(first, 0, 'stop')
  plans.push(once)
  for (let again = first + 1; again <= once.length; again++) plans.push(once.toSpliced(again, 0, 'stop'))
}
for (const plan of plans) await compareTrace(binary, plan, check => exercise(plan, check), '--pipeline')
console.log('Unit 17 pipeline:', plans.length, 'sequences,', plans.reduce((n, p) => n + p.length, 0), 'steps matched')
