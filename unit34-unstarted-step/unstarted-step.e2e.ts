import { expect, it } from 'vitest'
import { judge, runStepCrash } from './step-crash.ts'

it('recovers a second declaration with no start event and no tool execution', async () => {
  const unit = process.env.DSH_UNIT34_DIR!
  const id = 'u34-reused'
  const out = await runStepCrash({
    number: 34, unit, boundary: 'declared-before-start', executed: ['ARG_ALPHA'],
    checkPrefix(before) {
      expect(before.declarations.map(c => [c.turn,c.step,c.id,c.arg])).toEqual([
        [1,1,id,'ARG_ALPHA'], [1,2,id,'ARG_FRESH'],
      ])
      expect(before.calls.map(c => [c.turn,c.step,c.id,c.arg])).toEqual([[1,1,id,'ARG_ALPHA']])
    },
    checkRepair(before, tail) {
      const second = before.declarations[1]
      expect(tail[0]).toMatchObject({ type: 'tool/result', data: {
        turn: second.turn, step: second.step, error: { code: 'TOOL_NOT_STARTED' },
        message: { toolCallId: second.id, source: { kind: 'tool', callId: second.id }, isError: true },
      } })
      expect(tail[0].sourceEventSeqs).toBeUndefined()
    },
  })
  // Chrome has no tool/call head to supply a name or arguments for the second row.
  for (const rows of [out.cards,out.refreshed]) {
    expect(rows.map(row => [row.name,row.args])).toEqual([['unit32_probe',['ARG_ALPHA']],['',[]]])
  }
  const check = (output: object, reason?: string) => judge(unit, 34, id, output, reason)
  check(out)
  check({ ...out, declarations: out.declarations.slice(0,1) }, 'expected two declarations')
  check({ ...out, calls: [...out.calls,out.declarations[1]] }, 'expected only the first start')
  check({ ...out, cold: out.cold.slice(0,1) }, 'wrong repaired history')
  check({ ...out, cold: [out.cold[0], { ...out.cold[1], sources: [out.calls[0].seq] }] }, 'wrong repaired history')
  check({ ...out, errorCodes: ['', 'TOOL_OUTCOME_UNKNOWN'] }, 'wrong repaired history')
  check({ ...out, cards: [{ ...out.cards[0], values: ['notStarted'] },out.cards[1]] }, 'wrong restored cards')
  check({ ...out, refreshed: out.refreshed.toReversed() }, 'wrong restored cards')
  check({ ...out, newEffects: ['ARG_FRESH'] }, 'unexpected tool execution')
}, 120000)
