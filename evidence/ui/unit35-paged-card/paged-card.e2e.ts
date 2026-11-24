import { join } from 'node:path'
import { expect, it } from 'vitest'
import { judge, runStepCrash } from './step-crash.ts'
import { observePagedCards } from './paged-cards.ts'

const unit = process.env.DSH_UNIT35_DIR!
const id = 'u34-reused'
const firstTool = 'unit35_first_probe'
type Trace = Awaited<ReturnType<typeof observePagedCards>>

it.each(['together','separate'] as const)('prepends the two declarations %s in real Chrome', async mode => {
  const split = mode === 'separate'
  let observed: Trace | undefined
  const out = await runStepCrash({
    predictionBinary: join(unit, '../../../lean/properties/ui/unit35-paged-card/.lake/build/bin/unit35-judge'),
    unit: join(unit, '../../recovery/unit34-unstarted-step'), number: 34, firstTool, boundary: 'declared-before-start',
    executed: ['ARG_ALPHA'],
    checkPrefix(before) {
      expect(before.declarations.map(c => [c.id,c.name,c.arg])).toEqual([[id,firstTool,'ARG_ALPHA'],[id,'unit32_probe','ARG_FRESH']])
      expect(before.calls.map(c => [c.step,c.name])).toEqual([[1,firstTool]])
    },
    checkRepair(_before, tail) {
      expect(tail[0]).toMatchObject({ type: 'tool/result', data: { step: 2, error: { code: 'TOOL_NOT_STARTED' } } })
      expect(tail[0].sourceEventSeqs).toBeUndefined()
    },
    async visitPagedTranscript(page, sessionId, open, journal, script) {
      observed = await observePagedCards(page, sessionId, open, journal, mode, 'TOOL_NOT_STARTED', join(unit, '../../../lean/properties/ui/unit35-paged-card/.lake/build/bin/unit35-judge'), script)
      if (split) expect(observed.naturalCards).toEqual([observed.full.cards[1]])
    },
  })
  expect(out.refreshed).toEqual(out.cards)
  expect(out.cards).toEqual(observed?.full.cards)
  expect(out.oldEffects).toEqual(['ARG_ALPHA'])
  expect(out.newEffects).toEqual([])
  if (!observed) throw new Error('No browser observations')
  const trace = observed as Trace
  const { tail, own, full } = trace
  console.info('Chrome card heads', mode, JSON.stringify([tail.cards,own?.cards,full.cards]))
  const check = (output: object, reason?: string) => judge(unit, 35, id, output, reason)
  // Check the complete window independently even when an intermediate observation differs.
  check({ ...trace, own: null })
  check({ ...trace, own: null, tail: { ...tail, cards: [full.cards[1]] } }, 'premature card head')
  check({ ...trace, own: null, full: { ...full, cards: [full.cards[0], { ...full.cards[1], args: ['ARG_ALPHA'] }] } }, 'full history card mismatch')
  check({ ...trace, own: null, full: { ...full, cards: full.cards.toReversed() } }, 'full history card mismatch')
  if (split) {
    if (!own) throw new Error('Missing declaration-only window')
    check({ ...trace, tail: { ...tail, declarations: own.declarations } }, 'opening window')
    check({ ...trace, own: { ...own, cards: tail.cards } }, 'own declaration missing')
    check({ ...trace, own: { ...own, cards: [{ ...own.cards[0], name: firstTool }] } }, 'own declaration missing')
    check(trace)
  }
}, 120000)
