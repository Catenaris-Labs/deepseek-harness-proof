import { execFileSync, spawn } from 'node:child_process'
import { once } from 'node:events'
import { readFile, writeFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { join } from 'node:path'

// This disposable endpoint accepts only one test key and one fixed helper command.
export async function startLoopbackHelper(config) {
  const require = createRequire(import.meta.url)
  const { Server, utils } = require(process.env.DSH_U47_SSH2)
  const hostKey = join(config.root, 'host_key')
  const userKey = join(config.root, 'client_key')
  for (const path of [hostKey, userKey]) {
    execFileSync('ssh-keygen', ['-q', '-t', 'ed25519', '-N', '', '-f', path])
  }
  const clientKey = utils.parseKey(await readFile(userKey + '.pub'))
  const sessions = new Set()
  const workers = new Set()
  const observation = { signed: 0, commands: 0, helperPid: null }
  const server = new Server({ hostKeys: [await readFile(hostKey)] }, connection => {
    sessions.add(connection)
    connection.on('error', () => {})
    connection.once('close', () => sessions.delete(connection))
    connection.on('authentication', auth => {
      if (auth.method !== 'publickey' || auth.username !== 'fixture'
          || !auth.key.data.equals(clientKey.getPublicSSH())) return auth.reject()
      if (auth.signature) {
        if (clientKey.verify(auth.blob, auth.signature, auth.hashAlgo) !== true) return auth.reject()
        observation.signed++
      }
      auth.accept()
    })
    connection.on('session', accept => {
      accept().on('exec', (acceptCommand, reject, request) => {
        if (request.command !== 'delivery-helper' || observation.commands > 0) return reject()
        const channel = acceptCommand()
        const worker = spawn(process.execPath, [join(config.lib, 'helper.js')], {
          cwd: config.root, stdio: ['pipe', 'pipe', 'pipe'],
        })
        workers.add(worker)
        observation.commands++
        observation.helperPid = worker.pid
        channel.pipe(worker.stdin)
        worker.stdout.pipe(channel, { end: false })
        worker.stderr.pipe(channel.stderr, { end: false })
        worker.stdin.on('error', () => {})
        channel.once('close', () => worker.kill())
        worker.once('close', code => {
          workers.delete(worker)
          if (!channel.destroyed) { channel.exit(code ?? 1); channel.end() }
        })
      })
    })
  })
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  const shutdown = async () => {
    const closed = once(server, 'close')
    server.close()
    for (const session of sessions) session.end()
    for (const worker of workers) worker.kill()
    await closed
  }
  try {
    const port = server.address().port
    const knownHosts = join(config.root, 'known_hosts')
    const hostPublic = (await readFile(hostKey + '.pub', 'utf8')).trim()
    await writeFile(knownHosts, '[127.0.0.1]:' + port + ' ' + hostPublic + '\n', { mode: 0o600 })
    const child = spawn('/usr/bin/ssh', [
      '-F', '/dev/null', '-T', '-p', String(port), '-i', userKey, '-o', 'IdentitiesOnly=yes',
      '-o', 'IdentityAgent=none', '-o', 'BatchMode=yes', '-o', 'StrictHostKeyChecking=yes',
      '-o', 'UserKnownHostsFile=' + knownHosts, '-o', 'GlobalKnownHostsFile=/dev/null',
      'fixture@127.0.0.1', 'delivery-helper',
    ], { stdio: ['pipe', 'pipe', 'pipe'] })
    return { child, observation, shutdown }
  } catch (error) {
    await shutdown()
    throw error
  }
}
