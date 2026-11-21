import { createConnection } from 'node:net'

const [, , host, port, marker] = process.argv
const socket = createConnection({ host, port: Number(port) })
let reply = ''
socket.setEncoding('utf8')
socket.setTimeout(2_000, () => socket.destroy(Object.assign(new Error('connection timed out'), { code: 'ETIMEDOUT' })))
socket.on('connect', () => socket.end(marker))
socket.on('data', chunk => { reply += chunk })
socket.on('end', () => {
  process.stdout.write(JSON.stringify({ reply }) + '\n')
})
socket.on('error', error => {
  process.stdout.write(JSON.stringify({ errno: error.code }) + '\n')
  process.exitCode = 1
})
