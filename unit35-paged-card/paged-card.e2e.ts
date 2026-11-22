import { join } from 'node:path'
import { expect, it } from 'vitest'
import type { Page } from 'playwright'
import type { SessionEvent } from '@deepseek-ai/dsh-session'
import { cards, inspect, judge, runStepCrash } from './step-crash.ts'

const unit = process.env.DSH_UNIT35_DIR!
const id = 'u34-reused'
const firstTool = 'unit35_first_probe'
const limit = 15000

type HistoryPage = { cursor: number; hasMore: boolean; records: { type: string; event: SessionEvent }[] }

// The normal one-message cut includes its declaration. Deliver its contiguous result suffix first.
async function pageBudgets(page: Page, sessionId: string, split: boolean) {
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
        const cut = snapshot.records.findIndex(({ event }) => event.type === 'tool/result' && event.data.error?.code === 'TOOL_NOT_STARTED')
        if (resultOnly && cut > 0) {
          const opening = { ...frame.value, records: snapshot.records.slice(cut) }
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
      if (body.result.ok) older.push({ before: request.beforeSeq, through: request.throughSeq, response: body.result.value })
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

async function windowView(page: Page, events: SessionEvent[], count: number) {
  const { declarations, results } = inspect(events)
  return { declarations, results, cards: await cards(page, count) }
}

function readPage(data: HistoryPage) {
  expect(data.records.every(record => record.type === 'event')).toBe(true)
  return data.records.map(record => record.event)
}

type Window = Awaited<ReturnType<typeof windowView>>
type Trace = { tail: Window; own: Window | null; full: Window }

it.each(['together','separate'] as const)('prepends the two declarations %s in real Chrome', async mode => {
  const split = mode === 'separate'
  let observed: Trace | undefined
  const out = await runStepCrash({
    unit: join(unit, '../unit34-unstarted-step'), number: 34, firstTool, boundary: 'declared-before-start',
    executed: ['ARG_ALPHA'],
    checkPrefix(before) {
      expect(before.declarations.map(c => [c.id,c.name,c.arg])).toEqual([[id,firstTool,'ARG_ALPHA'],[id,'unit32_probe','ARG_FRESH']])
      expect(before.calls.map(c => [c.step,c.name])).toEqual([[1,firstTool]])
    },
    checkRepair(_before, tail) {
      expect(tail[0]).toMatchObject({ type: 'tool/result', data: { step: 2, error: { code: 'TOOL_NOT_STARTED' } } })
      expect(tail[0].sourceEventSeqs).toBeUndefined()
    },
    async visitPagedTranscript(page, sessionId, open, journal) {
      const wire = await pageBudgets(page, sessionId, split)
      await open()
      await expect.poll(() => wire.openings.length, { timeout: limit }).toBe(1)
      const natural = readPage(wire.natural[0])
      expect(natural[0]).toMatchObject({ type: 'assistant/message', data: { step: 2 } })
      const opening = wire.openings[0]
      const end = readPage(opening)
      expect(opening.hasMore).toBe(true)
      expect(end[0]).toMatchObject({ type: 'tool/result', data: { step: 2, error: { code: 'TOOL_NOT_STARTED' } } })
      const tail = await windowView(page, end, 1)
      await loadEarlierChatPage(page)
      await expect.poll(() => wire.older.length, { timeout: limit }).toBeGreaterThanOrEqual(1)
      const previous = wire.older[0]
      expect(previous.before).toBe(end[0].seq)
      expect(previous.response.cursor).toBe(previous.through)
      const previousEvents = readPage(previous.response)
      let olderEvents = previousEvents
      let own: Window | null = null
      if (split) {
        expect(previous.response.hasMore).toBe(true)
        expect(previousEvents.map(e => e.type)).toEqual(['assistant/message'])
        expect([...previousEvents,...end]).toEqual(natural)
        // A request before this declaration proves Chrome consumed its page. Hold its response until the DOM is sampled.
        if (!wire.older[1]) await loadEarlierChatPage(page)
        await expect.poll(() => wire.older.length, { timeout: limit }).toBe(2)
        const oldest = wire.older[1]
        expect(oldest.before).toBe(previousEvents[0].seq)
        expect(oldest.response.cursor).toBe(oldest.through)
        expect(oldest.response.hasMore).toBe(false)
        own = await windowView(page, [...previousEvents,...end], 1)
        wire.releaseOldest()
        olderEvents = [...readPage(oldest.response),...previousEvents]
      } else expect(previous.response.hasMore).toBe(false)
      const all = [...olderEvents,...end]
      expect(all.map(e => e.seq)).toEqual(Array.from({ length: opening.cursor + 1 }, (_, i) => i))
      expect(wire.live.every(event => event.type === 'session/end-seed')).toBe(true)
      expect(inspect(all)).toEqual(inspect(journal))
      const full = await windowView(page, all, 2)
      observed = { tail, own, full }
      if (split) {
        // Reload the Host's unmodified one-message snapshot. It has the same declaration and result as the middle page.
        wire.naturalOpen()
        await page.reload()
        await expect.poll(() => wire.natural.length, { timeout: limit }).toBe(2)
        expect(inspect(readPage(wire.natural[1]))).toEqual(inspect(natural))
        const native = await cards(page, 1)
        expect(native).toEqual([full.cards[1]])
        wire.allowNativePrepend()
        await loadEarlierChatPage(page)
        expect(await cards(page, 2)).toEqual(full.cards)
      }
      wire.finish()
    },
  })
  expect(out.refreshed).toEqual(out.cards)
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
