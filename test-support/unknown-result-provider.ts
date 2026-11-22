import { randomUUID } from 'node:crypto'
import { createServer } from 'node:http'

const args = { label: 'ARG_ALPHA' }
export async function model() {
  const seen: { review: boolean; results: { tool_use_id: string; content: unknown; is_error?: boolean }[] }[] = []
  const errors: string[] = []
  const server = createServer(async (req, res) => {
    try {
      if (!req.url?.endsWith('/messages')) { res.writeHead(404).end(); return }
      let body = ''
      for await (const chunk of req) body += chunk
      const blocks = JSON.parse(body).messages.flatMap((m: {content: unknown[]}) => m.content)
      const review = blocks.some((b: {text?: string}) => b.text?.includes('U39_REVIEW'))
      const results = blocks.filter((b: {type: string}) => b.type === 'tool_result')
      seen.push({ review, results })
      res.writeHead(200, { 'content-type': 'text/event-stream' })
      const send = (event: object) => res.write('data: ' + JSON.stringify(event) + '\n\n')
      send({ type: 'message_start', message: { id: randomUUID(), usage: { input_tokens: 10, output_tokens: 0 } } })
      if (!review && results.length) return // Park the next step while the test cuts the log.
      const repeat = review && results.length === 1 && JSON.stringify(results[0].content).includes('Its outcome is unknown')
      const call = !review || repeat
      const block = call ? { type: 'tool_use', id: repeat ? 'u39-new' : 'u39-old', name: 'unit32_probe', input: {} }
        : { type: 'text', text: 'U39_DONE' }
      send({ type: 'content_block_start', index: 0, content_block: block })
      if (call) send({ type: 'content_block_delta', index: 0, delta: { type: 'input_json_delta', partial_json: JSON.stringify(args) } })
      send({ type: 'content_block_stop', index: 0 })
      send({ type: 'message_delta', delta: { stop_reason: call ? 'tool_use' : 'end_turn' }, usage: { output_tokens: 2 } })
      send({ type: 'message_stop' })
      res.end()
    } catch (error) { errors.push(String(error)); res.destroy() }
  })
  await new Promise<void>((ok, fail) => { server.once('error', fail); server.listen(0, '127.0.0.1', ok) })
  const address = server.address()
  if (!address || typeof address === 'string') throw new Error('Missing local provider port')
  return { url: 'http://127.0.0.1:' + address.port, seen, errors,
    async close() { const done = new Promise<void>(ok => server.close(() => ok())); server.closeAllConnections(); await done } }
}
