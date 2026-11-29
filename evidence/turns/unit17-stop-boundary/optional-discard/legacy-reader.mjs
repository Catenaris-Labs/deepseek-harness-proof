// Run from the Host without the discard record (a v4 reader that predates the event) against the current writer's acknowledged prefix.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { pathToFileURL } from 'node:url'

const load = path => import(pathToFileURL(resolve(path)).href)
const { validateStoredEvents } = await load('packages/session/session-persistence/src/storage-contract.ts')
const { openTurnClosers } = await load('packages/core/session/src/repair.ts')
const samples = readFileSync(process.argv[2], 'utf8').trim().split('\n').map(line => JSON.parse(line))
const { events, sessionId } = samples.findLast(row => row.source === 'discard:acknowledged')
const decision = events.find(event => event.type === 'agent/inbox/claims-discarded')
assert.ok(decision)
assert.throws(() => validateStoredEvents({ id: sessionId }, events), /claims-discarded.*not marked ignorable/)
// A readable optional envelope by itself would resurrect exactly the discarded claims.
decision.ignorable = true
const legacy = validateStoredEvents({ id: sessionId }, events)
const restored = openTurnClosers(legacy, {kind: 'interrupted'})
  .flatMap(event => event.type === 'agent/inbox/spliced' ? event.data.inserted.map(message => message.id) : [])
assert.deepEqual(restored.sort(), [...decision.data.messageIds].sort())
console.log('v4 legacy reader: refused required discard; optional encoding admitted and restored both IDs')
