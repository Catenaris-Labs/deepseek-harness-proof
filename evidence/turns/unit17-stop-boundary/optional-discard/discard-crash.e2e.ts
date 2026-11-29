import { appendFile } from 'node:fs/promises'
import { expect, it } from 'vitest'
import { observeClaimCrash } from './claim-crash-harness.ts'
import { openTurnClosers } from '../../../../packages/core/session/src/repair.ts'
import { inboxProjectionDefinition as inbox } from '../../../../packages/core/agent-loop/src/inbox.ts'

it('checks explicit discard before turn/end and every prefix carrying the decision', async () => {
  const durable = process.env.DSH_DURABLE_DISCARD === '1'
  const { sessionId, prefix, step, turn, coldOpens } = await observeClaimCrash('discard')
  const ids = [step.id, turn.id]
  const decisions = prefix.flatMap(e => e.type === 'agent/inbox/claims-discarded' ? [e.data.messageIds] : [])
  expect(decisions).toEqual(durable ? [ids] : [])
  for (const { queues, restores } of coldOpens) {
    expect(queues).toEqual(durable ? { 'next-step': [], 'next-turn': [] } : { 'next-step': [step], 'next-turn': [turn] })
    expect(restores).toEqual(durable ? [] : [
      { target: 'next-step', start: 0, inserted: [step] }, { target: 'next-turn', start: 0, inserted: [turn] },
    ])
  }
  // A marker-free baseline cannot infer the caller's discard from the journal alone.
  if (!durable) return
  if (process.env.DSH_SESSION_DUMP) {
    await appendFile(process.env.DSH_SESSION_DUMP, JSON.stringify({
      source: 'discard:acknowledged', sessionId, events: prefix,
    }) + '\n')
  }
  for (const { log } of coldOpens) {
    const discarded = new Set<string>()
    for (const [index, event] of log.entries()) {
      if (event.type === 'agent/inbox/claims-discarded') for (const id of event.data.messageIds) discarded.add(id)
      if (event.type === 'agent/inbox/spliced') for (const m of event.data.inserted) discarded.delete(m.id)
      if (!discarded.size) continue
      const slice = log.slice(0, index + 1)
      const repair = openTurnClosers(slice, { kind: 'interrupted' })
      for (let count = 0; count <= repair.length; count++) {
        const partial = slice.concat(repair.slice(0, count))
        const opened = partial.concat(openTurnClosers(partial, { kind: 'interrupted' }))
        const state = opened.reduce((current, e) => inbox.apply(current, e), inbox.init())
        expect([...state['next-step'], ...state['next-turn']].filter(m => discarded.has(m.id)), 'discard-restored').toEqual([])
      }
    }
  }
}, 90000)
