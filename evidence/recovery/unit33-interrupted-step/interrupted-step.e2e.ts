import { pathToFileURL } from 'node:url'
import { it } from 'vitest'
import { observeStepCrash } from './step-crash.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

// Two steps of one Turn reuse `u33-reused`; the Host is killed after the second body
// returned but before its result was recorded. The observation is compared by smh.
const scenarios = [{ boundary: 'returned-RESULT_FRESH' as const }]
const inputs = (requestedInputs() as typeof scenarios | undefined) ?? scenarios
const unit = process.env.DSH_UNIT33_DIR!
it.each(inputs)('recovers the interrupted occurrence of a reused call ID without replay ($boundary)', input =>
  compareInputs(pathToFileURL(`${unit}/../../../lean/properties/recovery/unit33-interrupted-step/.lake/build/bin/unit33-judge`),
    '--observe', [input], ({ boundary }) => observeStepCrash({ number: 33, unit, boundary })), 120_000)
