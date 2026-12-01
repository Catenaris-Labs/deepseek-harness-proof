import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { it } from 'vitest'
import { observePagedCards } from './paged-cards.ts'
import { observeStepCrash } from './step-crash.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

// The second step's body returned before the crash; its result is recovered as unknown.
// Chrome receives the recovered history in three paging shapes. The observation is
// compared by smh.
const unit = process.env.DSH_UNIT36_DIR!
const firstTool = 'unit36_first_probe'
const modes = (['together', 'separate', 'declaration-only'] as const).map(mode => ({ mode }))
const inputs = (requestedInputs() as typeof modes | undefined) ?? modes

async function observe({ mode }: { mode: typeof modes[number]['mode'] }) {
  let view: Awaited<ReturnType<typeof observePagedCards>> | undefined
  const out = await observeStepCrash({
    unit: join(unit, '../../recovery/unit33-interrupted-step'), number: 33, firstTool, boundary: 'returned-RESULT_FRESH',
    async visitPagedTranscript(page, sessionId, open, journal, script) {
      view = await observePagedCards(page, sessionId, open, journal, mode, 'TOOL_OUTCOME_UNKNOWN', null, script)
    },
  })
  return { ...out, stages: view?.stages ?? null }
}

it.each(inputs)('recovers unknown outcomes with $mode paging in Chrome', input =>
  compareInputs(pathToFileURL(join(unit, '../../../lean/properties/ui/unit36-paged-unknown/.lake/build/bin/unit36-judge')),
    '--observe', [input], observe), 120_000)
