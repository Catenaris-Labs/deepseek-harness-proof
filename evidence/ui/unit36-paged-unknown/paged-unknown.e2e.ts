import { join } from 'node:path'
import { expect, it } from 'vitest'
import { observePagedCards } from './paged-cards.ts'
import { judge, runStepCrash } from './step-crash.ts'

const unit = process.env.DSH_UNIT36_DIR!
const id = 'u33-reused'
const firstTool = 'unit36_first_probe'

it.each(['together', 'separate', 'declaration-only'] as const)('recovers unknown outcomes with %s paging in Chrome', async mode => {
  let view: Awaited<ReturnType<typeof observePagedCards>> | undefined
  const out = await runStepCrash({
    predictionBinary: join(unit, '../../../lean/properties/ui/unit36-paged-unknown/.lake/build/bin/unit36-judge'),
    unit: join(unit, '../../recovery/unit33-interrupted-step'), number: 33, firstTool,
    boundary: 'returned-RESULT_FRESH', executed: ['ARG_ALPHA', 'ARG_FRESH'],
    checkPrefix(before) {
      expect(before.calls.map(c => [c.id, c.step, c.name, c.arg])).toEqual([
        [id, 1, firstTool, 'ARG_ALPHA'], [id, 2, 'unit32_probe', 'ARG_FRESH'],
      ])
    },
    checkRepair(before, tail) {
      expect(tail[0]).toMatchObject({ type: 'tool/result', sourceEventSeqs: [before.calls[1].seq],
        data: { turn: before.calls[1].turn, step: 2, error: { code: 'TOOL_OUTCOME_UNKNOWN' } } })
    },
    async visitPagedTranscript(page, sessionId, open, journal, script) {
      view = await observePagedCards(page, sessionId, open, journal, mode, 'TOOL_OUTCOME_UNKNOWN', join(unit, '../../../lean/properties/ui/unit36-paged-unknown/.lake/build/bin/unit36-judge'), script)
    },
  })
  if (!view) throw new Error('Missing Chrome observations')
  const trace = { ...out, ...view, mode }
  expect(out.refreshed).toEqual(out.cards)
  console.info(mode, JSON.stringify({ tail: view.tail.cards, own: view.own?.cards, full: view.full.cards,
    native: view.naturalCards, refreshed: out.refreshed, oldEffects: out.oldEffects, newEffects: out.newEffects }))
  const check = (output: object, reason?: string) => judge(unit, 36, id, output, reason)
  check({ ...trace, newEffects: ['ARG_FRESH'] }, 'wrong executions')
  check({ ...trace, refreshed: out.refreshed.toReversed() }, 'wrong refreshed cards')
  check({ ...trace, full: { ...view.full, results: [out.before[0], { ...out.cold[1], sources: [out.calls[0].seq] }] } }, 'wrong recovery')
  if (view.own) {
    check({ ...trace, own: { ...view.own, cards: [{ ...out.refreshed[1], args: ['ARG_ALPHA'] }] } }, 'wrong declaration card')
    check({ ...trace, own: { ...view.own, cards: [{ ...out.refreshed[1], values: ['notStarted'] }] } }, 'wrong declaration card')
  }
  check(trace)
}, 120000)
