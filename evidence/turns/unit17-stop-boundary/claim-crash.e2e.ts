import { expect, it } from 'vitest'
import { observeClaimCrash } from './claim-crash-harness.ts'

it('restores only the missing lane across two cold opens', async () => {
  const { step, turn, coldOpens } = await observeClaimCrash('partial')
  for (const { queues, restores } of coldOpens) {
    expect(queues).toEqual({ 'next-step': [step], 'next-turn': [turn] })
    expect(restores).toEqual([{ target: 'next-turn', start: 0, inserted: [turn] }])
  }
}, 90000)
