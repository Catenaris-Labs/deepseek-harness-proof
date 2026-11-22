import { expect, it } from 'vitest'
import { judge, runStepCrash } from './step-crash.ts'

it('recovers the interrupted occurrence of a reused call ID without replay', async () => {
  const unit = process.env.DSH_UNIT33_DIR!
  const id = 'u33-reused'
  const out = await runStepCrash({
    number: 33, unit, boundary: 'returned-RESULT_FRESH', executed: ['ARG_ALPHA','ARG_FRESH'],
    checkPrefix(before) {
      expect(before.calls.map(c => [c.id,c.arg])).toEqual([[id,'ARG_ALPHA'],[id,'ARG_FRESH']])
    },
    checkRepair(before, tail) {
      expect(tail[0]).toMatchObject({ sourceEventSeqs: [before.calls[1].seq], data: {
        turn: before.calls[1].turn, step: before.calls[1].step, error: { code: 'TOOL_OUTCOME_UNKNOWN' },
      } })
    },
  })
  for (const rows of [out.cards, out.refreshed]) expect(rows.map(c => c.args)).toEqual([['ARG_ALPHA'],['ARG_FRESH']])
  const check = (output: object, reason?: string) => judge(unit, 33, id, output, reason)
  check(out)
  check({ ...out, cold: out.cold.slice(0,1) }, 'wrong repaired history')
  check({ ...out, cold: [out.cold[0], { ...out.cold[1], sources: [out.calls[0].seq] }] }, 'wrong repaired history')
  check({ ...out, cold: [out.cold[0], { ...out.cold[1], payload: { id, failed: false, values: ['RESULT_FRESH'] } }] }, 'wrong repaired history')
  check({ ...out, cards: [{ ...out.cards[0], values: ['unknown'] },out.cards[1]] }, 'wrong restored cards')
  check({ ...out, refreshed: out.refreshed.toReversed() }, 'wrong restored cards')
  check({ ...out, newEffects: ['ARG_FRESH'] }, 'tool replayed')
}, 120000)
