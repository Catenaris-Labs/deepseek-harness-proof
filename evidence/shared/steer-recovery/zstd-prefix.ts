import { inboxProjectionDefinition } from '../../../../packages/core/agent-loop/src/inbox.ts'
// Read only the frame emitted by this test Host. Classify each possible byte count
// with the same incomplete-frame decoder and complete-record scanner as cold open.
import { expect } from 'vitest'
import { SessionLogScanner } from '../../../../packages/session/session-persistence-jsonl/src/format.ts'
import { decompressZstdFrame, decompressZstdPrefix, scanZstdFrames } from '../../../../packages/session/session-persistence-jsonl/src/zstd.ts'
import type { SessionEvent } from '@deepseek-ai/dsh-session'

// The backend encoder always emits a checksummed, dictionary-free frame.
function blockEnds(frame: Buffer) {
  const descriptor = frame[4]!
  expect(descriptor & 7).toBe(4)
  const singleSegment = (descriptor & 32) !== 0
  const sizeFlag = descriptor >>> 6
  const contentSizeBytes = sizeFlag === 0 ? Number(singleSegment) : 1 << sizeFlag
  let offset = 5 + Number(!singleSegment) + contentSizeBytes
  const ends: number[] = []
  for (;;) {
    const header = frame.readUIntLE(offset, 3)
    const type = (header >>> 1) & 3
    expect(type).not.toBe(3)
    offset += 3 + (type === 1 ? 1 : header >>> 3)
    ends.push(offset)
    if (header & 1) break
  }
  expect(offset + 4).toBe(frame.length)
  return ends
}

export async function scanAppend(prior: Buffer, frame: Buffer, before: readonly SessionEvent[], after: readonly SessionEvent[], id: string) {
  const oldFrames = scanZstdFrames(prior)
  expect(oldFrames.tornStart).toBeUndefined()
  const [header, ...history] = await Promise.all(oldFrames.frames.map(f => decompressZstdFrame(prior.subarray(f.start, f.end))))
  const baseline = Buffer.concat(history)
  expect(scanZstdFrames(frame).frames).toEqual([{ start: 0, end: frame.length }])
  const body = await decompressZstdFrame(frame)
  const ranges: { first: number, last: number, count: number }[] = []
  const middle: number[] = []
  const middlePlainBytes = new Set<number>()
  for (let end = 0; end <= frame.length; end++) {
    let plaintext = Buffer.alloc(0) as Buffer
    if (end === frame.length) plaintext = body
    else if (end > 0) {
      const prefix = frame.subarray(0, end)
      expect(scanZstdFrames(prefix)).toEqual({ frames: [], tornStart: 0 })
      // Production treats a decompression failure on a torn last frame as zero emitted bytes.
      try { plaintext = await decompressZstdPrefix(prefix) } catch {}
    }
    const scanner = new SessionLogScanner(header!)
    scanner.write(baseline)
    scanner.write(plaintext)
    const events = scanner.finish().events
    const count = events.length - before.length
    expect(count).toBeGreaterThanOrEqual(0)
    expect(events).toEqual(after.slice(0, events.length))
    const queues = events.reduce(inboxProjectionDefinition.apply, inboxProjectionDefinition.init())
    const copies = [...queues['next-turn'], ...queues['next-step']].filter(m => m.id === id)
    expect(copies.length).toBeLessThanOrEqual(1)
    if (copies.length === 0) {
      middle.push(end)
      middlePlainBytes.add(plaintext.length)
    }
    const last = ranges.at(-1)
    if (last?.count === count) last.last = end
    else ranges.push({ first: end, last: end, count })
  }
  expect(ranges[0].count).toBe(0)
  expect(ranges.at(-1)!.count).toBe(after.length - before.length)
  return { middle, summary: { bytes: frame.length, plainBytes: body.length, offsets: frame.length + 1, blockEnds: blockEnds(frame), middlePlainBytes: [...middlePlainBytes], ranges } }
}
