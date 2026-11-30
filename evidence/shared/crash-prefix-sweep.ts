// Cold-open every record prefix of real Host logs with this baseline's own repair and
// inbox projection, then check the crash-consistency invariants of the session journal.
//
// Persistence may expose any record prefix of a log: complete batches up to the crash and,
// for JSONL, the complete records of a torn final frame. Cold open appends
// openTurnClosers(prefix) as one ordinary batch, which can itself be torn, so every partial
// repair is opened a second time as well.
//
// Usage: node --import <host>/node_modules/tsx/dist/loader.mjs crash-prefix-sweep.ts <patched|original> <dump.ndjson> [--emit <out.ndjson>]
// With --emit, write this baseline's complete repair and violation kinds for every prefix instead of checking,
// so that two baselines' repairs of the same logs can be compared.
import { readFileSync, writeFileSync } from 'node:fs'
import { openTurnClosers } from '../../../../packages/core/session/src/repair.ts'
import { inboxProjectionDefinition } from '../../../../packages/core/agent-loop/src/inbox.ts'

// oxlint-disable-next-line typescript/no-explicit-any -- recorded JSON from both baselines
type Event = any
type Kind = 'turn-open' | 'approval-open' | 'tool-unanswered' | 'not-idempotent' | 'accepted-lost'
  | 'discard-restored' | 'steer-split' | 'claim-split' | 'job-unsettled' | 'cancel-claim'

const [baseline, dumpPath] = process.argv.slice(2)
if (baseline !== 'patched' && baseline !== 'original') throw new Error('baseline must be patched or original')
const logs: { source: string, sessionId: string, events: Event[] }[] = readFileSync(dumpPath!, 'utf8').trimEnd().split('\n').map(l => JSON.parse(l))

const jobRecovery = baseline === 'patched'
  ? await import(new URL('../../../../packages/jobs/jobs-local/src/recovery.ts', import.meta.url).href)
  : undefined

function repair(events: Event[], owner: string): Event[] {
  const turn = openTurnClosers(events, { kind: 'interrupted' })
  // A cold process has an empty registry. Freeze the audit clock for idempotence comparisons.
  if (!jobRecovery) return turn
  const { localJobAudit, interruptedJobs } = jobRecovery
  const state = events.reduce((prior, event) => localJobAudit.apply(prior, event), localJobAudit.init({ id: owner }))
  const jobs = interruptedJobs(state.pending, () => false, 2000000000000)
  const legacy = legacyJobAudit(events, owner)
  audits.compared++
  if (legacy.length > 0) audits.nonempty++
  if (JSON.stringify(jobs) !== JSON.stringify(legacy)) audits.mismatches.push(`${owner}@${events.length}`)
  return [...turn, ...jobs.map((data: Event) => ({ type: 'job/settled', data }))]
}

/** The fix's pre-projection audit: scan the owner's history directly. Kept here only as the equivalence oracle. */
function legacyJobAudit(events: Event[], owner: string): Event[] {
  const pending = new Map<string, Event>()
  for (const event of events) {
    if (event.type === 'job/registered' && event.data.owner === owner) pending.set(event.data.jobId, event.data)
    if (event.type === 'job/settled' && event.data.owner === owner) pending.delete(event.data.jobId)
  }
  return [...pending.values()].map(job => ({
    ...job, status: 'failed', cause: 'interrupted', producerReported: false, finishedAt: 2000000000000,
    detail: 'Host interrupted before a producer outcome was recorded',
  }))
}
const audits = { compared: 0, nonempty: 0, mismatches: [] as string[] }
const accepted = (m: Event) => (m.source?.kind === 'user' || m.source?.kind === 'retry') && 'rpcId' in m.source

/** Replay the production inbox projection, reporting the messages each splice removed. */
function lanes(events: Event[], visit?: (index: number, event: Event, removed: Event[]) => void) {
  let state = inboxProjectionDefinition.init()
  events.forEach((event, index) => {
    if (event.type === 'agent/inbox/spliced') {
      const { target, start, removedCount = 0 } = event.data
      visit?.(index, event, state[target as 'next-turn' | 'next-step'].slice(start, start + removedCount))
    }
    state = inboxProjectionDefinition.apply(state, event)
  })
  return state
}

/** Messages the full log deletes on purpose: a canceled removal never followed by a reinsertion. */
function deletedOnPurpose(full: Event[]) {
  const removedAt = new Map<string, number>()
  lanes(full, (index, event, removed) => {
    if (event.data.outcome !== 'canceled') return
    const reinserted = new Set(event.data.inserted.map((message: Event) => message.id))
    for (const m of removed) if (!reinserted.has(m.id)) removedAt.set(m.id, index)
  })
  for (const [id, at] of [...removedAt]) {
    if (full.slice(at + 1).some(e => (e.type === 'agent/inbox/spliced' && e.data.inserted.some((m: Event) => m.id === id))
      || (e.type === 'user/message' && e.data.id === id))) removedAt.delete(id)
  }
  return new Set(removedAt.keys())
}

/** Invariants of one opened log; `prefix` is the durable part before any repair. */
function violations(opened: Event[], prefix: Event[], full: Event[], purposeful: Set<string>, owner: string) {
  const found: { kind: Kind, detail: string }[] = []
  let open = 0
  for (const e of opened) {
    if (e.type === 'turn/start') open++
    if (e.type === 'turn/end') open = Math.max(0, open - 1)
  }
  if (open !== 0) found.push({ kind: 'turn-open', detail: `${open} open turn(s)` })
  const asked = new Set<string>()
  for (const e of opened) {
    if (e.type === 'approval/asked') asked.add(e.data.id)
    if (e.type === 'approval/decided') asked.delete(e.data.id)
  }
  for (const id of asked) found.push({ kind: 'approval-open', detail: id })
  // Independent of ToolCallRecovery: a declared call needs a result in its own turn and step.
  const declared = new Map<string, string>()
  for (const e of opened) {
    if (e.type === 'assistant/message') {
      for (const b of e.data.message.content) if (b.type === 'tool-call') declared.set(`${e.data.turn}/${e.data.step}/${b.id}`, b.id)
    }
    if (e.type === 'tool/result') declared.delete(`${e.data.turn}/${e.data.step}/${e.data.message.source.callId}`)
  }
  for (const id of declared.values()) found.push({ kind: 'tool-unanswered', detail: id })
  // Check the writable session’s audit independently of the jobs registry.
  const jobs = new Set<string>()
  for (const e of opened) {
    if (e.type === 'job/registered' && e.data.owner === owner) jobs.add(e.data.jobId)
    if (e.type === 'job/settled' && e.data.owner === owner) jobs.delete(e.data.jobId)
  }
  for (const id of jobs) found.push({ kind: 'job-unsettled', detail: id })
  if (repair(opened, owner).length !== 0) found.push({ kind: 'not-idempotent', detail: 'second open appends closers' })

  const state = lanes(opened)
  const delivered = new Set([...state['next-turn'], ...state['next-step']].map((m: Event) => m.id))
  for (const e of opened) if (e.type === 'user/message') delivered.add(e.data.id)
  const discarded = new Set<string>()
  for (const event of prefix) {
    if (event.type === 'agent/inbox/claims-discarded') {
      for (const id of event.data.messageIds) discarded.add(id)
    }
  }
  for (const id of discarded) {
    if (delivered.has(id)) found.push({ kind: 'discard-restored', detail: id })
  }
  const removedBy = new Map<string, Event>()
  const acceptedIds = new Map<string, Event>()
  lanes(prefix, (_index, event, removed) => {
    for (const m of event.data.inserted) if (accepted(m)) acceptedIds.set(m.id, m)
    for (const m of removed) removedBy.set(m.id, event)
  })
  const next = full[prefix.length]
  for (const id of acceptedIds.keys()) {
    if (discarded.has(id) || delivered.has(id) || purposeful.has(id)) continue
    const removal = removedBy.get(id)
    const recorded = prefix.some(e => e.type === 'user/message' && e.data.id === id)
    if (removal?.data.outcome === 'canceled' && removal === prefix.at(-1) && removal.data.target === 'next-turn'
      && next?.type === 'agent/inbox/spliced' && next.data.target === 'next-step'
      && next.data.inserted.some((m: Event) => m.id === id)) {
      found.push({ kind: 'steer-split', detail: id })
    } else if (removal !== undefined && removal.data.outcome === undefined && !recorded
      && prefix.slice(prefix.indexOf(removal)).some(e => e.type === 'step/end' || e.type === 'turn/end')) {
      // The claiming step or turn closed without its user/message. Only a live
      // cancellation does this, and repair treats the closed boundary as consuming the claim (issue 10).
      found.push({ kind: 'cancel-claim', detail: id })
    } else if (removal !== undefined && removal.data.outcome === undefined && !recorded) {
      found.push({ kind: 'claim-split', detail: id })
    } else found.push({ kind: 'accepted-lost', detail: id })
  }
  return found
}

// Web cancellation restores unadmitted input only on the patched baseline.
const allowed: Record<string, Kind[]> = {
  patched: [],
  original: ['steer-split', 'job-unsettled', 'cancel-claim', 'claim-split', 'approval-open'],
}
const seen = new Map<Kind, number>()
const unexpected: string[] = []
let opens = 0
let prefixes = 0
const [flag, emitPath] = process.argv.slice(4)
if (flag !== undefined) {
  if (flag !== '--emit' || !emitPath) throw new Error('usage: --emit <out.ndjson>')
  const rows: string[] = []
  for (const { source, sessionId, events: full } of logs) {
    const purposeful = deletedOnPurpose(full)
    for (let k = 0; k <= full.length; k++) {
      const prefix = full.slice(0, k)
      const closers = repair(prefix, sessionId)
      const kinds = [...new Set(violations(prefix.concat(closers), prefix, full, purposeful, sessionId).map(v => v.kind))].sort()
      rows.push(JSON.stringify({ source, k, closers: closers.map(e => ({ type: e.type, data: e.data })), kinds }))
    }
  }
  writeFileSync(emitPath, rows.join('\n') + '\n')
  process.exit(0)
}

for (const { source, sessionId, events: full } of logs) {
  if (!sessionId) throw new Error('missing owner in crash recording: ' + source)
  const purposeful = deletedOnPurpose(full)
  for (let k = 0; k <= full.length; k++) {
    const prefix = full.slice(0, k)
    const closers = repair(prefix, sessionId)
    prefixes++
    // j = closers.length is the completed repair; shorter j are torn repair batches.
    for (let j = 0; j <= closers.length; j++) {
      const partial = prefix.concat(closers.slice(0, j))
      const opened = partial.concat(repair(partial, sessionId))
      opens++
      // A torn repair batch that already wrote everything must equal the single repair.
      if (j === closers.length && JSON.stringify(opened.slice(prefix.length).map(e => e.data))
        !== JSON.stringify(closers.map(e => e.data))) unexpected.push(`${source}@${k}: repair is not stable`)
      for (const v of violations(opened, prefix, full, purposeful, sessionId)) {
        seen.set(v.kind, (seen.get(v.kind) ?? 0) + 1)
        if (!allowed[baseline]!.includes(v.kind)) unexpected.push(`${source}@${k}+${j}: ${v.kind} ${v.detail}`)
      }
    }
  }
}
const sources = new Set(logs.map(l => l.source.split(':').slice(0, 2).join(':')))
for (const where of audits.mismatches.slice(0, 20)) unexpected.push(`${where}: job audit projection differs from the history scan`)
if (jobRecovery && audits.nonempty === 0) unexpected.push('no prefix exercised a pending job audit')
console.log(JSON.stringify({ baseline, logs: logs.length, scenarios: sources.size, prefixes, opens,
  violations: Object.fromEntries(seen),
  ...(jobRecovery ? { jobAudit: { compared: audits.compared, nonempty: audits.nonempty, mismatches: audits.mismatches.length } } : {}) }))
for (const kind of allowed[baseline]!) {
  if (!seen.has(kind)) unexpected.push(`expected ${kind} on the ${baseline} baseline but none occurred`)
}
if (unexpected.length > 0) {
  console.error(unexpected.slice(0, 40).join('\n'))
  process.exit(1)
}
