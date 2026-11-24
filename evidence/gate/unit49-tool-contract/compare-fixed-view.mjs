import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'
import { isDeepStrictEqual } from 'node:util'
import { compareInputs } from '../../shared/compare-predictions.mjs'

const source = process.env.DSH_NATIVE_SOURCE_ROOT
  ? pathToFileURL(resolve(process.env.DSH_NATIVE_SOURCE_ROOT, 'packages/core/tools/src') + '/')
  : new URL('../../../upstream/packages/core/tools/src/', import.meta.url)
const { ToolsService } = await import(new URL('index.ts', source))
const { ToolExecutionPipeline } = await import(new URL('pipeline.ts', source))

async function observe({ catalog, checkpoints: { approved, dispatched } }) {
  const visible = new Map()
  const labels = new Map()
  const visits = []
  for (const [name, label] of catalog) {
    const definition = Object.freeze({
      name,
      isConcurrencySafe() { visits.push(this); return true },
      execute() { throw new Error('selection probe must not enter a body') },
    })
    visible.set(name, definition)
    labels.set(definition, label)
  }
  const agent = Object.freeze({ session: Object.freeze({ id: approved.identity.session }) })
  const signal = new AbortController().signal
  const registrations = new Map(Array.from(visible, ([name, definition]) => [name, { definition }]))
  // Only registry contents are supplied by the fixture. ToolsService owns
  // admission, the resulting scope-bound view and executable lookup.
  const tools = {
    view(scope) { assert.equal(scope, agent); return { registrations, visible } },
    executable: ToolsService.prototype.executable,
  }
  const toolSet = await ToolsService.prototype.resolve.call(tools, { agent, signal })
  const pipeline = new ToolExecutionPipeline({ tools })
  const tokens = new Map()
  function snapshot(i) {
    assert.equal(i.identity.agent, approved.identity.agent)
    assert.equal(i.identity.session, agent.session.id)
    assert.equal(i.identity.toolSet, approved.identity.toolSet)
    if (i.parentToken !== null && !tokens.has(i.parentToken)) {
      tokens.set(i.parentToken, Symbol('parent'))
    }
    return Object.freeze({ name: i.name, agent, toolSet, signal, callId: i.identity.callId,
      parent: tokens.get(i.parentToken), rootCallId: i.root, arguments: JSON.parse(i.args) })
  }

  try {
    const original = snapshot(approved)
    return [original, snapshot(dispatched)].map(current => {
      const offset = visits.length
      // This public classifier uses the default Native resolver. The
      // classifier's receiver identifies the selected definition by reference.
      const mode = pipeline.executionMode(current)
      const selected = visits.slice(offset)
      assert.equal(selected.length, mode.kind === 'parallel' ? 1 : 0)
      const parentMatches = current.parent === original.parent
      const rootMatches = current.rootCallId === original.rootCallId
      return {
        definition: selected.length ? labels.get(selected[0]) : null,
        parentMatches, rootMatches,
        invocationMatches: parentMatches && rootMatches && current.callId === original.callId &&
          current.agent === original.agent && current.toolSet === original.toolSet &&
          current.name === original.name && isDeepStrictEqual(current.arguments, original.arguments),
      }
    })
  } finally {
    toolSet.dispose()
  }
}

const baseline = { identity: { session: 's', callId: 'one', agent: 0, toolSet: 0 },
  parentToken: 0, root: 'root-a', name: 'alpha', args: '{}' }
const pairs = [
  [baseline, { ...baseline, parentToken: 1 }],
  [{ ...baseline, parentToken: null }, baseline],
  [baseline, { ...baseline, parentToken: null }],
  [baseline, { ...baseline, root: 'root-b' }],
  // Controls for binding, selected definition identity and lookup failure.
  [baseline, baseline],
  [baseline, { ...baseline, identity: { ...baseline.identity, callId: 'other' } }],
  [baseline, { ...baseline, name: 'beta' }],
  [baseline, { ...baseline, name: 'missing' }],
]
const catalogs = [
  [['alpha', 17], ['beta', 23]],
  [['beta', 17], ['alpha', 23]],
]
const inputs = catalogs.flatMap(catalog => pairs.map(([approved, dispatched]) =>
  ({ catalog, checkpoints: { approved, dispatched } })))
await compareInputs(new URL('../../../lean/properties/gate/unit49-tool-contract/.lake/build/bin/unit49-judge', import.meta.url),
  '--fixed-view', inputs, observe)
