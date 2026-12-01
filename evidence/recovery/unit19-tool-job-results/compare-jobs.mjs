import { setImmediate as flush } from 'node:timers/promises'
import { Context } from '../../../upstream/vendor/cordis/lib/index.js'
import Projections from '../../../upstream/packages/session/session-projection/src/index.ts'
import Agents from '../../../upstream/packages/core/agent/src/index.ts'
import Jobs from '../../../upstream/packages/jobs/jobs-local/src/index.ts'
import { compareInputs } from '../../shared/compare-predictions.mjs'

async function observe(ops) {
  const ctx = new Context()
  const producers = new Map()
  try {
    await ctx.plugin(Projections)
    await ctx.plugin(Agents)
    await ctx.plugin(Jobs)
    ctx.jobs.attachController('differential')
    for (const label of ['A', 'B']) {
      const p = Promise.withResolvers()
      const id = ctx.jobs.start({
        label, kind: 'test-task', run(handle) {
          producers.set(label, { handle, settle: p.resolve })
          return { cancel() { p.resolve({status: 'killed'}) }, done: p.promise }
        }
      })
      producers.get(label).id = id
    }
    const state = label => {
      const { id } = producers.get(label)
      return [ctx.jobs.get(id).status, ctx.jobs.readAt(id, 0).chunks.map(c => c.text)]
    }
    const rows = []
    for (const { action, label, text } of ops) {
      const { id, handle, settle } = producers.get(label)
      let reply = []
      if (action === 'appendLine') handle.append(text)
      else if (action === 'finish' || action === 'fail' || action === 'kill') {
        if (action === 'kill') ctx.jobs.kill(id)
        else settle({ status: action === 'finish' ? 'completed' : 'failed' })
        await flush()
      }
      else if (action === 'read') reply = ctx.jobs.read(id).chunks.map(c => c.text)
      else if (action === 'view') reply = ctx.jobs.readAt(id, 0).chunks.map(c => c.text)
      rows.push({ reply, a: state('A'), b: state('B') })
    }
    return rows
  } finally {
    for (const p of producers.values()) p.settle({ status: 'completed' })
    await flush()
    await ctx.fiber.dispose()
  }
}
const inputs = []
for (const [a, b] of [['A', 'B'], ['B', 'A']]) for (const reader of [a, b]) for (const settled of [a, b]) {
  for (const terminal of ['finish', 'fail', 'kill']) for (const action of ['read', 'view']) {
    const op = (action, label, text = '') => ({ action, label, text })
    inputs.push([op('appendLine', a, 'first-' + a), op('appendLine', b, 'first-' + b), op(action, reader),
    op(terminal, settled), op('appendLine', a, 'late-' + a), op('appendLine', b, 'late-' + b),
    op('read', a), op('read', b), op('read', reader)])
  }
}
for (const label of ['A', 'B']) {
  for (const first of ['finish', 'fail', 'kill']) {
    for (const next of ['finish', 'fail', 'kill'].filter(action => action !== first)) {
      inputs.push([first, next, 'view'].map(action => ({ action, label, text: '' })))
    }
  }
}
inputs.push([{ action: 'appendLine', label: 'A', text: '' }, { action: 'view', label: 'A', text: '' }])
await compareInputs(new URL('../../../lean/properties/recovery/unit19-tool-job-results/.lake/build/bin/unit19-judge', import.meta.url), '--jobs', inputs, observe)
