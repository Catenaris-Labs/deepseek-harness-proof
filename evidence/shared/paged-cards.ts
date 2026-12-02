import { execFileSync } from 'node:child_process'
import { type StepScript } from './step-crash.ts'
import { expect } from 'vitest'
import type { Page } from 'playwright'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { cards, inspect, modelVariant, shownCards } from './step-crash.ts'

const limit = 15000
type HistoryPage = { cursor: number; hasMore: boolean; records: { type: string; event: SessionEvent }[] }

// The normal one-message cut includes its declaration. Deliver its contiguous result suffix first.
async function pageBudgets(page: Page, sessionId: string, split: boolean, code: string, header?: SessionEvent<'request/header'>) {
  const openings: HistoryPage[] = []
  const live: SessionEvent[] = []
  const natural: HistoryPage[] = []
  const older: { before: number; through: number; response: HistoryPage }[] = []
  const releaseOldest = Promise.withResolvers<void>()
  page.once('close', () => releaseOldest.resolve())
  let paging = true
  let resultOnly = true
  const allowNativePrepend = Promise.withResolvers<void>()
  page.once('close', () => allowNativePrepend.resolve())
  await page.routeWebSocket('**/api/remote.mux', client => {
    const server = client.connectToServer()
    const streams = new Set<string>()
    client.onMessage(raw => {
      const frame = JSON.parse(String(raw))
      const request = frame.payload?.args?.request
      if (paging && frame.type === 'open' && frame.endpoint === 'session/follow' && request?.address?.sessionId === sessionId) {
        streams.add(frame.streamId)
        request.maxMessages = 1
        delete request.turnWindow
        server.send(JSON.stringify(frame))
      } else server.send(raw)
    })
    server.onMessage(raw => {
      const frame = JSON.parse(String(raw))
      if (streams.has(frame.streamId) && frame.type === 'item' && frame.value?.type === 'snapshot') {
        const snapshot: HistoryPage = frame.value
        natural.push(snapshot)
        const cut = snapshot.records.findIndex(({ event }) => event.type === 'tool/result' && event.data.error?.code === code)
        if (resultOnly && cut > 0) {
          const records = snapshot.records.slice(cut)
          // Diagnostic only. Preserve the start's sequence slot with a log-only header from this journal.
          // This lets the Host serve the declaration alone on the next contiguous, unmodified page.
          if (header) {
            const start = snapshot.records[cut - 1].event
            expect(start).toMatchObject({ type: 'tool/call', data: { step: 2 } })
            records.unshift({ type: 'event', event: { ...header, seq: start.seq, time: start.time } })
          }
          const opening = { ...frame.value, records }
          openings.push(opening)
          client.send(JSON.stringify({ ...frame, value: opening }))
          return
        }
      }
      if (streams.has(frame.streamId) && frame.type === 'item' && frame.value?.type === 'event') live.push(frame.value.event)
      client.send(raw)
    })
  })
  await page.route('**/api/session/page', async route => {
    const frame = route.request().postDataJSON()
    const request = frame.payload.args.request
    if (!paging || request.address.sessionId !== sessionId || request.beforeSeq === undefined) return route.continue()
    if (resultOnly && split && openings[0]?.records[0]?.event.seq === request.beforeSeq) {
      request.maxMessages = 1
      delete request.turnWindow
    }
    if (!resultOnly) await allowNativePrepend.promise
    const response = await route.fetch({ postData: frame })
    try {
      const body = await response.json()
      if (!body.result.ok) throw new Error('Host rejected history page')
      older.push({ before: request.beforeSeq, through: request.throughSeq, response: body.result.value })
      // A short transcript can prefetch the oldest page while the middle window is on screen.
      if (split && request.beforeSeq === natural[0]?.records[0]?.event.seq) await releaseOldest.promise
      await route.fulfill({ response })
    } finally { await response.dispose() }
  })
  return { live, natural, openings, older, releaseOldest: releaseOldest.resolve, naturalOpen() { resultOnly = false }, allowNativePrepend: allowNativePrepend.resolve, finish() { paging = false } }
}

async function loadEarlierChatPage(page: Page) {
  // Prefetch changes the accessible label on this same button while a response is held.
  await page.locator('[data-chat-history] button').evaluate(button => (button as HTMLButtonElement).focus({ preventScroll: true }))
  await page.keyboard.press('Enter')
}

async function windowView(page: Page, events: SessionEvent[], count: number, observing = false) {
  const { declarations, calls, results } = inspect(events)
  return { declarations, calls, results, cards: await (observing ? shownCards : cards)(page, count) }
}

function readPage(data: HistoryPage) {
  expect(data.records.every(record => record.type === 'event')).toBe(true)
  return data.records.map(record => record.event)
}

export async function observePagedCards(page: Page, sessionId: string, open: () => Promise<void>, journal: SessionEvent[],
    mode: 'together' | 'separate' | 'declaration-only', code: 'TOOL_NOT_STARTED' | 'TOOL_OUTCOME_UNKNOWN',
    binary: string | null, script: StepScript) {
  const split = mode !== 'together'
  // With no binary, the cards of each paging stage are reported instead of compared.
  const plan = binary === null ? null : JSON.parse(execFileSync(binary, ['--browser-pages', ...modelVariant()], {
    input: JSON.stringify({id:1, input:{script, split, hideStart:mode === 'declaration-only'}}) + '\n', encoding:'utf8',
  })).output
  let index = 0
  const stages: unknown[] = []
  // The number of cards to wait for at the next stage: the prediction's, else the fork's.
  const count = (fork: number) => plan?.[index]?.length ?? fork
  function check(actual: Awaited<ReturnType<typeof cards>>) {
    if (plan === null) { stages.push(actual); index++ } else expect(actual).toEqual(plan[index++])
  }
  const header = mode === 'declaration-only' ? journal.find(e => e.type === 'request/header') : undefined
  if (mode === 'declaration-only' && !header) throw new Error('Missing log-only control event')
  const wire = await pageBudgets(page, sessionId, split, code, header)
  await open()
  await expect.poll(() => wire.openings.length, { timeout: limit }).toBe(1)
  const natural = readPage(wire.natural[0])
  expect(natural[0]).toMatchObject({ type: 'assistant/message', data: { step: 2 } })
  const opening = wire.openings[0]
  const end = readPage(opening)
  expect(opening.hasMore).toBe(true)
  expect(end[header ? 1 : 0]).toMatchObject({ type: 'tool/result', data: { step: 2, error: { code } } })
  const tail = await windowView(page, end, count(1), plan === null)
  check(tail.cards)
  await loadEarlierChatPage(page)
  await expect.poll(() => wire.older.length, { timeout: limit }).toBeGreaterThanOrEqual(1)
  const previous = wire.older[0]
  expect(previous.before).toBe(end[0].seq)
  expect(previous.response.cursor).toBe(previous.through)
  const previousEvents = readPage(previous.response)
  let olderEvents = previousEvents
  let own: Awaited<ReturnType<typeof windowView>> | null = null
  if (split) {
    expect(previous.response.hasMore).toBe(true)
    expect(previousEvents.map(e => e.type)).toEqual(header || code === 'TOOL_NOT_STARTED' ? ['assistant/message'] : ['assistant/message', 'tool/call'])
    if (header) {
      expect(end[0].type).toBe('request/header')
      expect([...previousEvents, ...end].map(e => e.seq)).toEqual(natural.map(e => e.seq))
      expect(end.slice(1)).toEqual(natural.slice(2))
    } else expect([...previousEvents, ...end]).toEqual(natural)
    // A request before this declaration proves Chrome consumed its page. Hold its response until the DOM is sampled.
    if (!wire.older[1]) await loadEarlierChatPage(page)
    await expect.poll(() => wire.older.length, { timeout: limit }).toBe(2)
    const oldest = wire.older[1]
    expect(oldest.before).toBe(previousEvents[0].seq)
    expect(oldest.response.cursor).toBe(oldest.through)
    expect(oldest.response.hasMore).toBe(false)
    own = await windowView(page, [...previousEvents,...end], count(1), plan === null)
    check(own.cards)
    wire.releaseOldest()
    olderEvents = [...readPage(oldest.response),...previousEvents]
  } else expect(previous.response.hasMore).toBe(false)
  const all = [...olderEvents,...end]
  expect(all.map(e => e.seq)).toEqual(Array.from({ length: opening.cursor + 1 }, (_, i) => i))
  expect(wire.live.every(event => event.type === 'session/end-seed')).toBe(true)
  // Apart from the single masked start in the isolated control, every event comes from the real journal.
  const expected = journal.filter(e => e.seq <= opening.cursor).map(e => header && e.seq === end[0].seq ? end[0] : e)
  expect(all).toEqual(expected)
  const full = await windowView(page, all, count(2), plan === null)
  check(full.cards)
  let naturalCards: Awaited<ReturnType<typeof cards>> | null = null
  if (split) {
    // Reload the Host's unmodified one-message snapshot. It includes all durable starts in this window.
    wire.naturalOpen()
    await page.reload()
    await expect.poll(() => wire.natural.length, { timeout: limit }).toBe(2)
    expect(inspect(readPage(wire.natural[1]))).toEqual(inspect(natural))
    const native = await (plan === null ? shownCards : cards)(page, count(1))
    check(native)
    naturalCards = native
    wire.allowNativePrepend()
    await loadEarlierChatPage(page)
    check(await (plan === null ? shownCards : cards)(page, count(2)))
  }
  if (plan !== null) expect(index).toBe(plan.length)
  wire.finish()
  return { tail, own, full, naturalCards, stages }
}
